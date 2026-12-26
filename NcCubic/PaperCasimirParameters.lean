/- A-v66, prop:pg-casimir. Parameter space in the dual projective space. -/
module
public import NcCubic.PaperCasimirSheaf
public import NcCubic.PaperCasimirLinear
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0

@[expose] public noncomputable section
namespace NcCubic.Paper.Casimir
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 800000
variable {n k m : ℕ}

/-- Hyperplanes are taken up to scalar, and stability is tested with every
choice of nonzero defining linear form. -/
def hyperplanes (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3) :
    Set (ℙ ℂ (Covector (n+1))) :=
  {L | ∀ (α : Covector (n+1)) (hα : α ≠ 0), Projectivization.mk ℂ α hα = L →
    Stable F P hF (hypersurface (linear (n+1) α) (linear_degree α))}

variable (F : CubicPolynomial (n+1)) (P : Trivector (n+1))
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+1))) (hP : HasBlockTrivector P b)

include hF0 hgrad hP in
theorem hyperplane_iff (α : Covector (n+1)) (hα : α ≠ 0) :
    Stable F P hF (hypersurface (linear (n+1) α) (linear_degree α)) ↔ α ∈ (passive b).range := by
  rw [stable_iff_central F P hF0 hF hgrad _ _ (linear_irreducible hα),
    block_central_iff F P hF hgrad b hP α, mem_passive]

include hF0 hgrad hP in
theorem mk_mem_hyperplanes (α : Covector (n+1)) (hα : α ≠ 0) :
    Projectivization.mk ℂ α hα ∈ hyperplanes F P hF ↔ α ∈ (passive b).range := by
  constructor
  · intro h
    exact (hyperplane_iff F P hF0 hF hgrad b hP α hα).mp (h α hα rfl)
  · intro h β hβ he
    obtain ⟨a,rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ β α hβ hα).mp he
    exact (hyperplane_iff F P hF0 hF hgrad b hP _ hβ).mpr (Submodule.smul_mem _ a h)

include hF0 hgrad hP in
/-- The projective linear image of the passive covectors is exactly the set
of Poisson hyperplanes, including the empty case. -/
theorem hyperplanes_eq_range :
    hyperplanes F P hF = Set.range (Projectivization.map (passive b) (passive_injective b)) := by
  ext L
  induction L using Projectivization.ind with
  | _ α hα =>
    rw [mk_mem_hyperplanes F P hF0 hF hgrad b hP α hα]
    constructor
    · rintro ⟨c,rfl⟩
      have hc : c ≠ 0 := fun hz => hα (hz ▸ map_zero _)
      exact ⟨Projectivization.mk ℂ c hc,rfl⟩
    · rintro ⟨l,hl⟩
      rw [← Projectivization.mk_rep l, Projectivization.map_mk] at hl
      obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hα _).mp hl.symm
      exact ⟨a • l.rep, (map_smul _ _ _).trans ha⟩

include hF0 hgrad hP in
def hyperplanesEquiv :
    ℙ ℂ (Fin m → ℂ) ≃ hyperplanes F P hF :=
  by
    rw [hyperplanes_eq_range F P hF0 hF hgrad b hP]
    exact Equiv.ofInjective _ (Projectivization.map_injective (passive b) (passive_injective b))

theorem hyperplanes_empty (b₀ : Module.Basis (BlockIndex k 0) ℂ (CoordinateSpace (n+1)))
    (hP₀ : HasBlockTrivector P b₀) (hf : F ≠ 0) (hg : HasIsolatedGradientZero F) :
    hyperplanes F P hF = ∅ := by
  rw [hyperplanes_eq_range F P hf hF hg b₀ hP₀]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨l,_⟩
  exact l.rep_nonzero (Subsingleton.elim _ _)

/-- In dual coordinates indexed by the chosen block basis, this sets
exactly the active variables equal to zero. -/
def dualCoordinates (k m : ℕ) : BlockIndex k m → MvPolynomial (Fin m) ℂ :=
  Sum.elim (fun _ => 0) X

def restriction (k m : ℕ) : MvPolynomial (BlockIndex k m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (dualCoordinates k m)

theorem restriction_leftInverse (k m : ℕ) :
    (restriction k m).comp (rename Sum.inr) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [restriction, dualCoordinates]

theorem restriction_surjective (k m : ℕ) : Function.Surjective (restriction k m) := by
  intro g
  exact ⟨rename Sum.inr g, DFunLike.congr_fun (restriction_leftInverse k m) g⟩

def activeIdeal (k m : ℕ) : Ideal (MvPolynomial (BlockIndex k m) ℂ) :=
  Ideal.span (Set.range fun i : Fin k × Fin 3 => X (Sum.inl i))

/-- Equality of homogeneous ideals, before taking the projective scheme. -/
theorem restriction_ker (k m : ℕ) : RingHom.ker (restriction k m) = activeIdeal k m := by
  let I := activeIdeal k m
  let Q := Ideal.Quotient.mkₐ ℂ I
  have he : Q.comp ((rename Sum.inr).comp (restriction k m)) = Q := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp only [AlgHom.comp_apply, restriction, aeval_X, dualCoordinates,
        Sum.elim_inl, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self i))).symm
    · simp [restriction, dualCoordinates]
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q f = 0
    rw [← DFunLike.congr_fun he f, AlgHom.comp_apply, AlgHom.comp_apply, hf, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (aeval_X (dualCoordinates k m) (Sum.inl i))

def gradedRestriction (k m : ℕ) :
    homogeneousSubmodule (BlockIndex k m) ℂ →+*ᵍ homogeneousSubmodule (Fin m) ℂ where
  toRingHom := (restriction k m).toRingHom
  map_mem := by
    intro d x hx
    have hg : ∀ i, (dualCoordinates k m i).IsHomogeneous 1 := by
      rintro (i|j)
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _
    have h := IsHomogeneous.aeval hx (dualCoordinates k m) hg
    rw [one_mul] at h
    exact h

/-- The parameter scheme as a closed projective linear subspace. -/
abbrev parameterScheme (m : ℕ) := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin m) ℂ)

abbrev dualSpace (k m : ℕ) := AlgebraicGeometry.Proj (homogeneousSubmodule (BlockIndex k m) ℂ)

def inclusion (k m : ℕ) : parameterScheme m ⟶ dualSpace k m :=
  Proj.map (gradedRestriction k m)
    (Proj.irrelevant_le_map_of_surjective _ (restriction_surjective k m))

theorem inclusion_closed (k m : ℕ) : IsClosedImmersion (inclusion k m) :=
  Proj.isClosedImmersion_map_of_surjective' (gradedRestriction k m) (restriction_surjective k m)

theorem parameterScheme_positive (m : ℕ) (hm : 0 < m) :
    parameterScheme m = ProjectiveAmbient (m-1) := by
  cases m with
  | zero => omega
  | succ m => rfl

theorem parameterScheme_empty : IsEmpty (parameterScheme 0) := by
  change IsEmpty (ProjectiveSpectrum (homogeneousSubmodule (Fin 0) ℂ))
  constructor
  intro p
  apply p.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro d hd g hg
  have h : g.IsHomogeneous d := hg
  have hz : g = 0 := by
    apply MvPolynomial.ext
    intro t
    have ht : t = 0 := by ext i; exact Fin.elim0 i
    exact h.coeff_eq_zero (by rw [ht]; simp [hd.ne])
  rw [hz]
  exact zero_mem _

include hF0 hgrad hP in
/-- A nonzero linear equation defines a Poisson hyperplane precisely when
its dual coordinates solve the homogeneous equations of this immersion. -/
theorem hyperplane_scheme_criterion (α : Covector (n+1)) (hα : α ≠ 0) :
    Stable F P hF (hypersurface (linear (n+1) α) (linear_degree α)) ↔
      RingHom.ker (gradedRestriction k m) ≤ RingHom.ker (eval fun i => α (b i)) := by
  change _ ↔ RingHom.ker (restriction k m) ≤ _
  rw [hyperplane_iff F P hF0 hF hgrad b hP α hα, mem_passive, restriction_ker, activeIdeal,
    Ideal.span_le]
  constructor
  · rintro h _ ⟨⟨s,i⟩,rfl⟩
    exact RingHom.mem_ker.mpr ((eval_X _).trans (h s i))
  · intro h s i
    have hz := RingHom.mem_ker.mp (h (Set.mem_range_self (s,i)))
    rwa [eval_X] at hz

end NcCubic.Paper.Casimir
