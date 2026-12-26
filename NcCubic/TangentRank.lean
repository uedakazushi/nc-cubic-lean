/- Sharp maps on a subspace, and the projective tangent hyperplane. -/
module
public import NcCubic.GenericRank

@[expose] public noncomputable section
namespace NcCubic.BlockRank
open Module LinearMap Matrix MvPolynomial ProjectiveRank
open scoped Classical

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {W : Submodule ℂ V} {b : Dual ℂ V →ₗ[ℂ] V}

/-- A choice of extension of covectors suffices; the pushforward identity
below proves that its effect is forced. -/
def onSubspace (h : b.range ≤ W) : Dual ℂ W →ₗ[ℂ] W :=
  (b.codRestrict W fun φ => h ⟨φ,rfl⟩).comp (Subspace.dualLift W)

theorem push_onSubspace (hb : ∀ φ : Dual ℂ V, φ (b φ) = 0) (h : b.range ≤ W) :
    W.subtype.comp ((onSubspace h).comp W.subtype.dualMap) = b := by
  have skew (φ ψ : Dual ℂ V) : φ (b ψ) = - ψ (b φ) := by
    have hh := hb (φ + ψ)
    rw [map_add, LinearMap.add_apply, map_add, map_add, hb, hb, zero_add, add_zero] at hh
    exact add_eq_zero_iff_eq_neg.mp hh
  ext φ
  apply Module.eval_apply_injective ℂ
  ext ψ
  change ψ (b ((Subspace.dualLift W) (W.subtype.dualMap φ))) = ψ (b φ)
  rw [skew, skew ψ φ, Subspace.dualLift_of_mem (h (mem_range_self b ψ))]
  rfl

theorem rank_onSubspace [FiniteDimensional ℂ V]
    (hb : ∀ φ : Dual ℂ V, φ (b φ) = 0) (h : b.range ≤ W) :
    finrank ℂ (onSubspace h).range = finrank ℂ b.range := by
  have hr := congrArg (fun f : Dual ℂ V →ₗ[ℂ] V => finrank ℂ f.range)
    (push_onSubspace hb h)
  change finrank ℂ (W.subtype.comp ((onSubspace h).comp W.subtype.dualMap)).range = _ at hr
  rw [range_comp, range_comp_of_range_eq_top _
    (range_eq_top.mpr (dualMap_surjective_of_injective W.injective_subtype)),
    ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq] at hr
  exact hr

end

variable {k m : ℕ}
def differential (F : Poly k m) (x : Space k m) : Dual ℂ (Space k m) :=
  form (fun i => eval x (pderiv i F))

/-- The sharp map used for rank is exactly the biderivation on all
polynomials in the block coordinates. -/
theorem eval_blockBracket {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (g h : Poly k m) :
    eval x (JacobianBlocks.blockBracket f g h) =
    differential h x (sharp m (grad F x) (differential g x)) := by
  unfold differential JacobianBlocks.blockBracket JacobianBlocks.sumBracket
  rw [map_sum, sharp_form, form_extend]
  apply Finset.sum_congr rfl
  intro s _
  rw [cross_apply, vec3_dotProduct]
  simp only [Jacobian.bracket, map_add, map_mul, map_sub, block, grad_eq hsum, part, Matrix.cons_val]
  ring

theorem tangent_to_fibre (F : Poly k m) (x : Space k m) :
    (sharp m (grad F x)).range ≤ (differential F x).ker := by
  rintro _ ⟨φ, rfl⟩
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ _).surjective φ
  rw [mem_ker, sharp_form, differential, form_extend]
  exact Finset.sum_eq_zero (fun s _ => dot_self_cross (grad F x s) (block u s))

/-- In the frame given by x, the projective tangent space is V/ℂx. -/
abbrev ambientSharp (F : Poly k m) (x : Space k m) :=
  quotientSharp (sharp m (grad F x)) (ℂ ∙ x)

/-- At a nonzero point on the cubic this is ker dFₓ / ℂx
inside the projective tangent space. -/
def tangent (F : Poly k m) (x : Space k m) : Submodule ℂ (Space k m ⧸ (ℂ ∙ x)) :=
  (differential F x).ker.map (ℂ ∙ x).mkQ

theorem euler_tangent {F : Poly k m} (hF : F.IsHomogeneous 3)
    {x : Space k m} (hx : eval x F = 0) : (ℂ ∙ x) ≤ (differential F x).ker := by
  rw [Submodule.span_singleton_le_iff_mem, mem_ker]
  change (fun i => eval x (pderiv i F)) ⬝ᵥ x = 0
  rw [dotProduct_comm]
  simpa [dotProduct, hx] using congrArg (eval x) hF.sum_X_mul_pderiv

theorem ambient_range_le (F : Poly k m) (x : Space k m) :
    (ambientSharp F x).range ≤ tangent F x := by
  rintro _ ⟨φ,rfl⟩
  exact ⟨_, tangent_to_fibre F x ⟨(ℂ ∙ x).mkQ.dualMap φ,rfl⟩, rfl⟩

def restrictedSharp (F : Poly k m) (x : Space k m) := onSubspace (ambient_range_le F x)

theorem restricted_rank (F : Poly k m) (x : Space k m) :
    finrank ℂ (restrictedSharp F x).range = finrank ℂ (ambientSharp F x).range :=
  rank_onSubspace (quotientSharp_alternating (sharp_alt _) _) _

end NcCubic.BlockRank
