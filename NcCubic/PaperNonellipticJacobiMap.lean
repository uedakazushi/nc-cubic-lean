/- The geometric Jacobi lift as a linear injection on the entire
space containing the quadratic coefficients. This stronger form also
detects equations over nonreduced coefficient algebras. -/
module

public import NcCubic.Geometry.ChartJacobiDivisibility
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Geometry Stacks.ProjectiveChart
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Array (N : ℕ) := Fin N → Fin N → Fin N → CubicPolynomial N

variable {N : ℕ} (F : CubicPolynomial N)

/-- The linear constraints used in the divergence proof. -/
structure Valid (J : Array N) : Prop where
  skew : ∀ i j k, J j i k = -J i j k
  cyclic : ∀ i j k, J j k i = J i j k
  degree : ∀ i j k, (J i j k).IsHomogeneous 3
  closed : ∀ i j, divergence3 J i j = 0
  horizontal : ∀ i j, gradientContract3 F J i j = 0

def space : Submodule ℂ (Array N) where
  carrier := {J | Valid F J}
  zero_mem' := by
    constructor <;> intros <;> simp [divergence3, gradientContract3]
    exact (homogeneousSubmodule _ _ _).zero_mem
  add_mem' := by
    intro J K h g
    change Valid F J at h
    change Valid F K at g
    constructor
    · intro i j k
      simp only [Pi.add_apply, h.skew i j k, g.skew i j k, neg_add]
    · intro i j k
      simp only [Pi.add_apply, h.cyclic i j k, g.cyclic i j k]
    · exact fun i j k => (h.degree i j k).add (g.degree i j k)
    · intro i j
      unfold divergence3
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (h.closed i j) (g.closed i j)).trans (add_zero _)
    · intro i j
      unfold gradientContract3
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (h.horizontal i j) (g.horizontal i j)).trans (add_zero _)
  smul_mem' := by
    intro c J h
    change Valid F J at h
    constructor
    · intro i j k
      simp only [Pi.smul_apply, h.skew i j k, smul_neg]
    · intro i j k
      simp only [Pi.smul_apply, h.cyclic i j k]
    · exact fun i j k => (homogeneousSubmodule _ _ _).smul_mem c (h.degree i j k)
    · intro i j
      simp only [divergence3, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, pderiv_C_mul,
        ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (h.closed i j)
    · intro i j
      simp only [gradientContract3, Pi.smul_apply, MvPolynomial.smul_eq_C_mul,
        mul_left_comm _ (C c), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (h.horizontal i j)

/-- The ordinary Jacobiator (half the Schouten self-bracket). -/
def jq (hF : F.IsHomogeneous 3) (P : Trivector N) : space F :=
  ⟨jacobiArray (contractionCoefficients F P),
   ⟨jacobiArray_swap_first _ (contraction_skew F P), jacobiArray_cyclic _,
    contraction_jacobiArray_isHomogeneous F P hF,
    divergence3_jacobiArray _ (contraction_skew F P) (divergence2_contraction F P),
    gradientContract3_jacobiArray F _ (contraction_skew F P) (contraction_gradient_zero F P)⟩⟩

theorem divisibility_injective (hN : 5 ≤ N) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hiso : HasIsolatedGradientZero F) (J : space F)
    (h : ∀ i j k l, F ∣ eulerWedge3 J.val i j k l) : J = 0 := by
  have hv : Valid F J.val := J.property
  obtain ⟨Q,hs,hd,he⟩ := exists_euler_quotient F hF0 hF J.val hv.skew hv.degree h
  apply Subtype.ext
  funext i j k
  exact euler_divisibility_lift_vanishes hN F hF0 hF hiso J.val hv.skew hv.cyclic
    hv.degree hv.closed hv.horizontal Q hs hd he i j k

section Charts
variable {n : ℕ} (G : CubicPolynomial (n+1))

abbrev Chart (i : Fin (n+1)) := CubicPolynomial n ⧸ Ideal.span {dehomCoeff ℂ i G}
abbrev Values := ∀ i, Fin (n+1) → Fin (n+1) → Fin (n+1) → Chart G i

def chartMap (i : Fin (n+1)) : CubicPolynomial (n+1) →ₐ[ℂ] Chart G i :=
  (Ideal.Quotient.mkₐ ℂ _).comp (aeval fun k => (finSuccEquiv' i k).elim 1 MvPolynomial.X)

theorem chartMap_eq (i : Fin (n+1)) (p : CubicPolynomial (n+1)) :
    chartMap G i p = Ideal.Quotient.mk _ (dehomCoeff ℂ i p) := by
  rw [dehomCoeff_eq_aeval ℂ i p]
  rfl

/-- The four-index array obtained by inserting the Euler field and
restricting to the standard chart, modulo the actual equation. -/
def toCharts : space G →ₗ[ℂ] Values G where
  toFun J := fun i j k l => chartMap G i (eulerWedge3 J.val i j k l)
  map_add' := by
    intro J K
    funext i j k l
    simp only [Pi.add_apply, Submodule.coe_add, ← map_add]
    apply congrArg (chartMap G i)
    simp only [eulerWedge3, Pi.add_apply]
    ring
  map_smul' := by
    intro c J
    funext i j k l
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, ← map_smul]
    apply congrArg (chartMap G i)
    simp only [eulerWedge3, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
    ring

theorem clear_denominator (i : Fin (n+1)) (d : ℕ) (p : CubicPolynomial (n+1))
    (hp : p.IsHomogeneous d) :
    (algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) (X i)) ^ d *
      (chartRingEquiv ℂ i (dehomCoeff ℂ i p)).val =
      algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) p := by
  rw [chartRingEquiv_dehomCoeff ℂ i d p (by simpa using hp)]
  simp only [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  rw [← map_pow, mul_comm]
  exact IsLocalization.mk'_spec (ChartLocalization i) p
    (⟨(X i)^d,⟨d,rfl⟩⟩ : Submonoid.powers (X i))

theorem localized_mem (hG : G.IsHomogeneous 3) (J : space G) (hz : toCharts G J = 0)
    (i j k l : Fin (n+1)) :
    algebraMap (CubicPolynomial (n+1)) (ChartLocalization i)
      (eulerWedge3 J.val i j k l) ∈
      Ideal.span {algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) G} := by
  have hv : Valid G J.val := J.property
  have he : chartMap G i (eulerWedge3 J.val i j k l) = 0 :=
    congrFun (congrFun (congrFun (congrFun hz i) j) k) l
  rw [chartMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at he
  obtain ⟨a,ha⟩ := he
  apply Ideal.mem_span_singleton.mpr
  refine ⟨algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) (X i) *
    (chartRingEquiv ℂ i a).val,?_⟩
  rw [← clear_denominator i 4 _ (eulerWedge3_isHomogeneous J.val hv.degree i j k l),
    ha, map_mul, HomogeneousLocalization.val_mul, ← clear_denominator i 3 G hG]
  ring

theorem toCharts_injective (hN : 5 ≤ n+1) (hG0 : G ≠ 0) (hG : G.IsHomogeneous 3)
    (hiso : HasIsolatedGradientZero G) : Function.Injective (toCharts G) := by
  apply (LinearMap.ker_eq_bot.mp _)
  rw [LinearMap.ker_eq_bot']
  intro J hz
  apply divisibility_injective G hN hG0 hG hiso
  intro a b c d
  have hv : Valid G J.val := J.property
  have hs := eulerWedge3_swap_first J.val hv.skew a b c d
  by_cases he : a = b
  · subst b
    have h : eulerWedge3 J.val a a c d = 0 := by
      have h2 : (2 : CubicPolynomial (n+1)) * eulerWedge3 J.val a a c d = 0 := by
        linear_combination hs
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [h]
    exact dvd_zero _
  · apply LocalizedPrincipalIdeal.dvd_of_two_localizations a b he G _
      (localized_mem G hG J hz a b c d)
    have hb := localized_mem G hG J hz b a c d
    rw [hs,map_neg] at hb
    exact (Ideal.neg_mem_iff _).mp hb

end Charts
end NcCubic.Paper.JacobiRestriction
