/- A basis presenting F as a sum of blocks gives an isomorphism
of the schemes cut out by the two equations, over Spec ℂ. -/
module
public import NcCubic.PaperFibresCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted.Coordinates
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading quotientMk mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open Geometry.CanonicalHypersurface (embedding equationIdeal)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {k m N n : ℕ}
section
variable {σ τ : Type} {I : Join.GrIdeal σ} {J : Join.GrIdeal τ}
    (φ : homogeneousSubmodule σ ℂ →+*ᵍ homogeneousSubmodule τ ℂ)
    (h : I.toIdeal ≤ J.toIdeal.comap φ.toRingHom)

def descent : quotientGrading I →+*ᵍ quotientGrading J where
  toRingHom := Ideal.quotientMap J.toIdeal φ.toRingHom h
  map_mem hx := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact mk_mem_quotientGrading J (φ.map_mem hp)

theorem descent_surjective (ho : Function.Surjective φ) :
    Function.Surjective (descent φ h) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := ho p
  exact ⟨Ideal.Quotient.mk _ q,rfl⟩

def induce (ho : Function.Surjective φ) : Join.scheme J ⟶ Join.scheme I :=
  Proj.map (descent φ h) (Proj.irrelevant_le_map_of_surjective _ (descent_surjective φ h ho))

theorem induce_inclusion (ho : Function.Surjective φ) :
    induce φ h ho ≫ Join.inclusion I = Join.inclusion J ≫
      Proj.map φ (Proj.irrelevant_le_map_of_surjective _ ho) := by
  rw [induce,Join.inclusion,Join.inclusion,← Proj.map_comp,← Proj.map_comp]
  exact Proj.map_congr (GradedRingHom.ext fun _ => rfl) _ _

end

variable (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace N))
    (F : CubicPolynomial N) (hF : F.IsHomogeneous 3)

theorem forward_ideal :
    (equationIdeal F hF).toIdeal ≤
      (cubicIdeal (polynomialInBasis F b)).toIdeal.comap (forward b).toRingHom := by
  rw [cubicIdeal_eq (BlockHessian.homogeneous_in_basis hF b)]
  change Ideal.span {F} ≤ _
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_span_singleton_self (polynomialInBasis F b)

theorem backward_ideal :
    (cubicIdeal (polynomialInBasis F b)).toIdeal ≤
      (equationIdeal F hF).toIdeal.comap (backward b).toRingHom := by
  rw [cubicIdeal_eq (BlockHessian.homogeneous_in_basis hF b),
    Ideal.span_singleton_le_iff_mem,Ideal.mem_comap]
  change backward b (forward b F) ∈ Ideal.span {F}
  rw [cancel]
  exact Ideal.mem_span_singleton_self _

def cubicIso : cubic (polynomialInBasis F b) ≅ Geometry.CanonicalHypersurface.scheme F hF where
  hom := induce _ (forward_ideal b F hF) (onto_forward b)
  inv := induce _ (backward_ideal b F hF) (onto_backward b)
  hom_inv_id := by
    apply (cancel_mono (Join.inclusion (cubicIdeal (polynomialInBasis F b)))).mp
    rw [Category.assoc,induce_inclusion,← Category.assoc,induce_inclusion,
      Category.assoc,Category.id_comp]
    exact (congrArg (Join.inclusion _ ≫ ·) (ambientIso b).hom_inv_id).trans (Category.comp_id _)
  inv_hom_id := by
    apply (cancel_mono (Join.inclusion (equationIdeal F hF))).mp
    rw [Category.assoc,induce_inclusion,← Category.assoc,induce_inclusion,
      Category.assoc,Category.id_comp]
    exact (congrArg (Join.inclusion _ ≫ ·) (ambientIso b).inv_hom_id).trans (Category.comp_id _)

theorem cubicIso_inclusion :
    (cubicIso b F hF).hom ≫ embedding F hF =
      Join.inclusion (cubicIdeal (polynomialInBasis F b)) ≫ (ambientIso b).hom :=
  induce_inclusion _ (forward_ideal b F hF) (onto_forward b)

theorem cubicIso_over {G : CubicPolynomial (n+1)} (hG : G.IsHomogeneous 3)
    (c : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+1))) :
    (cubicIso c G hG).hom ≫ embedding G hG ≫ projToSpecCoeff ℂ n =
      cubicToCoeff (polynomialInBasis G c) := by
  rw [← Category.assoc,cubicIso_inclusion,Category.assoc,ambientIso_over,cubicToCoeff]

end NcCubic.Paper.Fibres.Weighted.Coordinates
