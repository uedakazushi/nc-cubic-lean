/- The rational map and its independent first integrals on the ambient
space and on the cubic, A-v66, prop:pg-first-integrals. -/
module
public import NcCubic.PaperFibresGeneric
public import NcCubic.PaperLogDisplay

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
open BlockRank JacobianBlocks MvPolynomial CubicLocus
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Fibres
open Log Module
variable {k m n : ℕ}

theorem exists_chart (h : 0 < m+k) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Chart k m I) := by
  cases m with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact ⟨Fin k,inferInstance,⟨withoutCenter k⟩⟩
  | succ m => exact ⟨Base k m,inferInstance,⟨withCenter k m⟩⟩

/-- Each of the affine presentations is rational, with genuine complex
derivative given by the displayed map on the quotient tangent. -/
structure Rational {K M : ℕ} (p : Base k m → Poly K M) (hp : Graded p) : Prop where
  existence : ∃ (I : Type) (_ : Fintype I), Nonempty (Chart k m I)
  indeterminacy : ∀ x (hx : x ≠ 0),
    projectiveMap p hp (Projectivization.mk ℂ x hx) = none ↔ ∀ i, eval x (p i) = 0
  presentation : ∀ (I : Type) [Fintype I] (C : Chart k m I),
    Function.Injective C.inclusion ∧
    (∀ z (hz : z ≠ 0), point z hz ∈ Set.range C.inclusion ↔ z C.pivot ≠ 0) ∧
    (∀ x i, C.affine p x i = eval x (p (C.slot i)) / eval x (p C.pivot) ^ C.d i) ∧
    ∀ x (hx : x ≠ 0) (h : eval x (p C.pivot) ≠ 0),
      projectiveMap p hp (Projectivization.mk ℂ x hx) =
        some (C.inclusion (C.affine p x)) ∧
      AnalyticAt ℂ (C.affine p) x ∧
      ∀ v, fderiv ℂ (C.affine p) x v = C.projectiveDifferential p hp x h ((ℂ ∙ x).mkQ v)

theorem rational {K M : ℕ} (p : Base k m → Poly K M) (hp : Graded p) (h : 0 < m+k) :
    Rational p hp := by
  refine ⟨exists_chart h,projectiveMap_indeterminacy p hp,?_⟩
  intro I _ C
  exact ⟨C.inclusion_injective,C.inclusion_range,C.affine_apply p,
    fun x hx hv => ⟨C.projectiveMap_eq hp x hx hv,C.analyticAt_affine p x hv,
      fun v => C.fderiv_affine p x v hv⟩⟩

/-- We use k+1 blocks so that deleting the last block is unambiguous also
for a single block. The ambient base has dimension m+k and the restricted
base has dimension n−2(k+1). Each chart is required to meet a Zariski-dense
open of the source. The kernel identities hold throughout its maximal-rank
locus, including points outside that smaller dense open. -/
structure FirstIntegrals (n : ℕ) (F : Poly (k+1) m) (f : Potentials (k+1) m)
    (hf : ∀ s, (f s).IsHomogeneous 3) : Prop where
  cone : ∀ x g h, eval x (blockBracket f g h) =
    differential h x (sharp m (grad F x) (differential g x))
  independent : ∀ x, (∀ s, grad F x s ≠ 0) →
    Function.Surjective (dvalues (system f) x) ∧
    (sharp m (grad F x)).range = (dvalues (system f) x).ker
  ambient : Rational (system f) (weight_system hf)
  restricted : Rational (truncated f) (weight_truncated hf)
  base : Function.Injective (embedBase k m) ∧
    ∀ z (hz : z ≠ 0), point z hz ∈ Set.range (embedBase k m) ↔ sumActive z = 0
  ordinary : m = 0 → Nonempty (WeightedSpace k m ≃ Projectivization ℂ (Values k 0))
  restriction : ∀ x, eval x F = 0 → ∀ hx,
    (projectiveMap (truncated f) (weight_truncated hf) (Projectivization.mk ℂ x hx)).map
      (embedBase k m) = projectiveMap (system f) (weight_system hf) (Projectivization.mk ℂ x hx)
  basePoint : ∀ x, x ≠ 0 → values (system f) x = 0 →
    finrank ℂ (ambientSharp F x).range ≤ 2*(k+1)-2 ∧
    finrank ℂ (restrictedSharp F x).range ≤ 2*(k+1)-2
  ambientChart : ∀ (I : Type) [Fintype I] (C : Chart (k+1) m I),
    Fintype.card I = m+k ∧
    Generically 0 (fun x => RegularAt F x ∧ eval x (system f C.pivot) ≠ 0) ∧
    ∀ x, x ≠ 0 → RegularAt F x → ∀ h : eval x (system f C.pivot) ≠ 0,
      let D := C.projectiveDifferential (system f) (weight_system hf) x h
      Function.Surjective D ∧ (ambientSharp F x).range = D.ker ∧
      finrank ℂ (ambientSharp F x).range = 2*(k+1)
  cubicChart : ∀ (I : Type) [Fintype I] (C : Chart k m I),
    Fintype.card I + 2*(k+1) = n ∧
    Generically F (fun x => RegularAt F x ∧ eval x (truncated f C.pivot) ≠ 0) ∧
    ∀ x, x ≠ 0 → eval x F = 0 → RegularAt F x → ∀ h : eval x (truncated f C.pivot) ≠ 0,
      let D := C.restrictedDifferential F (truncated f) (weight_truncated hf) x h
      Function.Surjective D ∧ (restrictedSharp F x).range = D.ker ∧
      finrank ℂ (restrictedSharp F x).range = 2*(k+1)

theorem firstIntegrals {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1)+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) (hi : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) :
    FirstIntegrals n F f hf := by
  obtain ⟨ha,hc⟩ := generic_charts (he ▸ hN) hf hsum hF hp hn
  refine ⟨eval_blockBracket hsum,fun x hg =>
    ⟨dvalues_surjective hsum x hg,sharp_eq_ker hsum x hg⟩,
    rational _ _ (by omega),rational _ _ (by omega),⟨embedBase_injective,embedBase_range⟩,
    ?_,base_on_cubic hsum hf,?_,?_,?_⟩
  · rintro rfl
    exact ⟨ordinaryEquiv k⟩
  · intro x hx hb
    rw [restricted_rank]
    exact ⟨rank_drop hsum hf hx hb,rank_drop hsum hf hx hb⟩
  · intro I _ C
    refine ⟨by have := C.dim; omega,ha I C,?_⟩
    intro x hx hr hv
    obtain ⟨hs,hk⟩ := C.ambient_kernel hsum hf x hx hr hv
    exact ⟨hs,hk,(regular_ranks hx hr).2⟩
  · intro I _ C
    refine ⟨by have := C.dim; omega,hc I C,?_⟩
    intro x hx hz hr hv
    obtain ⟨z,hz'⟩ := normal_exists hi x hx
    have hn' : differential F x ≠ 0 := fun e => zero_ne_one ((e ▸ hz') : (0 : Dual ℂ _) z = 1)
    obtain ⟨hs,hk⟩ := C.restricted_kernel hsum hf hF x hx hz hn' hr hv
    exact ⟨hs,hk,(restricted_rank F x).trans (regular_ranks hx hr).2⟩

end Fibres

def FibresStatement : Prop :=
  ∀ (n k m : ℕ), 5 ≤ n+2 → n+2 = 3*(k+1)+m →
  ∀ (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3), HasBlockTrivector P b →
      polynomialInBasis F b = ∑ s, part f s →
    (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g h) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis h b)) ∧
    Fibres.FirstIntegrals n (polynomialInBasis F b) f hf

theorem fibres : FibresStatement := by
  intro n k m hN he F hF hne hs P b f hf hP hsum
  have hi := (smooth_iff_isolated_gradient F hF hne).mp hs
  exact ⟨normalForm_bracket_covariance F P b f hP hsum,
    Fibres.firstIntegrals hN he hf hsum (BlockHessian.homogeneous_in_basis hF b)
      (basis_prime (by omega) hF hi b) (basis_partials_ne hF hi b)
      ((PlaneGradient.isolated_in_basis_iff F b).mpr hi)⟩

end NcCubic.Paper
