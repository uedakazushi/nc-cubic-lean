/- Detecting Euler multiples on the standard affine charts. -/
module
public import NcCubic.PaperEulerCoefficients
public import NcCubic.Geometry.ProjectiveRepresentative
public import NcCubic.Geometry.ChartJacobiDivisibility

@[expose] public noncomputable section
namespace NcCubic.Paper.Euler
open MvPolynomial Geometry AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 800000

variable {N n : ℕ}

/-- On the chart zᵢ ≠ 0, the numerator of the bracket of zⱼ/zᵢ and zₖ/zᵢ
is the corresponding coefficient of E ∧ q. The formula is valid in the
localization before passing to the degree-zero subring. -/
theorem ratio_numerator (q : Fin N → Fin N → CubicPolynomial N)
    (hs : ∀ i j, q j i = -q i j) (i j k : Fin N) :
    algebraMap (CubicPolynomial N) (ChartLocalization i) (eulerWedge2 q i j k) =
      algebraMap (CubicPolynomial N) (ChartLocalization i) (X i) ^ 3 *
        LocalizedPoisson.bracket (Submonoid.powers (X i)) (ChartLocalization i) q
          (chartCoordinate i j) (chartCoordinate i k) := by
  let f := algebraMap (CubicPolynomial N) (ChartLocalization i)
  let x := f (X i)
  have he (l : Fin N) : f (X l) = x * chartCoordinate i l := by
    rw [mul_comm]
    exact (IsLocalization.mk'_spec (ChartLocalization i) (X l) (chartDenominator i)).symm
  let D := LocalizedPoisson.bracket (Submonoid.powers (X i)) (ChartLocalization i) q
  have hq (a b : Fin N) : f (q a b) = D (f (X a)) (f (X b)) := by
    unfold D f
    rw [LocalizedPoisson.bracket_algebraMap, JacobiCriterion.bracket_coordinates]
  change f (eulerWedge2 q i j k) = x ^ 3 * D (chartCoordinate i j) (chartCoordinate i k)
  rw [eulerWedge2, map_add, map_sub, map_mul, map_mul, map_mul, hq, hq, hq, he j, he k]
  change x * D (x * chartCoordinate i j) (x * chartCoordinate i k) -
    x * chartCoordinate i j * D x (x * chartCoordinate i k) +
    x * chartCoordinate i k * D x (x * chartCoordinate i j) = _
  unfold D
  rw [LocalizedPoisson.bracket_mul_left q hs, LocalizedPoisson.bracket_mul_right,
    LocalizedPoisson.bracket_mul_right, LocalizedPoisson.bracket_mul_right,
    LocalizedPoisson.bracket_self q hs, LocalizedPoisson.bracket_skew q hs (chartCoordinate i j) x]
  ring

/-- Evaluate the actual glued operation on a standard affine chart. -/
theorem chart_bracket (q : Fin (n+1) → Fin (n+1) → CubicPolynomial (n+1))
    (hd : ∀ i j, (q i j).IsHomogeneous 2) (i : Fin (n+1)) (a b : ProjectiveChartRing i) :
    let e := homogeneousSectionsEquiv (isHomogeneous_X ℂ i) Nat.one_pos
    (ambientProjectiveBracket q hd).bracket _ (e a) (e b) =
      e (HomogeneousBasic.bracket q hd Nat.one_pos (isHomogeneous_X ℂ i) a b) := by
  let e := homogeneousSectionsEquiv (isHomogeneous_X ℂ i) Nat.one_pos
  let s : PositiveBasicIndex n := ⟨⟨1,Nat.one_pos⟩,⟨X i,isHomogeneous_X ℂ i⟩⟩
  have h := (ambientBasisBracket q hd).gluedBracket_restrict
    (positiveBasicOpen s) (e a) (e b) s le_rfl
  have hid : (homOfLE (le_rfl : positiveBasicOpen s ≤ positiveBasicOpen s)).op =
      𝟙 (Opposite.op (positiveBasicOpen s)) := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id] at h
  exact h.trans (HomogeneousSections.bracket_equiv q hd Nat.one_pos
    (isHomogeneous_X ℂ i) a b)

/-- Vanishing on the structure sheaf forces the full polynomial Euler-wedge
identity, since localization away from a variable is injective. -/
theorem eulerWedge2_eq_zero_of_ambient_zero
    (q : Fin (n+1) → Fin (n+1) → CubicPolynomial (n+1))
    (hd : ∀ i j, (q i j).IsHomogeneous 2) (hs : ∀ i j, q j i = -q i j)
    (hz : ∀ (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)),
      (ambientProjectiveBracket q hd).bracket U a b = 0)
    (i j k : Fin (n+1)) : eulerWedge2 q i j k = 0 := by
  let e := homogeneousSectionsEquiv (isHomogeneous_X ℂ i) Nat.one_pos
  let r := Stacks.ProjectiveChart.ratio ℂ i
  have hh : HomogeneousBasic.bracket q hd Nat.one_pos (isHomogeneous_X ℂ i) (r j) (r k) = 0 := by
    apply e.injective
    rw [map_zero]
    exact (chart_bracket q hd i (r j) (r k)).symm.trans (hz _ _ _)
  have hv := congrArg HomogeneousLocalization.val hh
  rw [HomogeneousBasic.bracket_val, projectiveRatio_val, projectiveRatio_val,
    HomogeneousLocalization.val_zero] at hv
  apply IsLocalization.injective (ChartLocalization i)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i))
  rw [ratio_numerator q hs, hv, mul_zero, map_zero]

end NcCubic.Paper.Euler
