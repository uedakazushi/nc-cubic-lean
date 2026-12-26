/- A-v66, prop:pg-casimir. The local equation G/X_i^d and its bracket
on standard opens and arbitrary homogeneous refinements of them. -/
module
public import NcCubic.PaperCasimirPolynomial
public import NcCubic.Geometry.HomogeneousLogHamiltonian
public import NcCubic.Geometry.LocalizedPrincipalIdeal
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Casimir
open MvPolynomial Geometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N d : ℕ}

/-- The homogeneous element G/X_i^d in the degree zero chart ring. -/
def equation (G : CubicPolynomial N) (hG : G.IsHomogeneous d) (i : Fin N) :
    ProjectiveChartRing i :=
  HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin N) ℂ)
    (isHomogeneous_X ℂ i) d G
      (by simpa only [nsmul_eq_mul,Nat.cast_id,mul_one,mem_homogeneousSubmodule] using hG)

theorem equation_clear (G : CubicPolynomial N) (hG : G.IsHomogeneous d) (i : Fin N) :
    algebraMap (CubicPolynomial N) (ChartLocalization i) (X i) ^ d *
      (equation G hG i).val = algebraMap (CubicPolynomial N) (ChartLocalization i) G := by
  change _ * Localization.mk G (⟨(X i)^d,by exact ⟨d,rfl⟩⟩ : Submonoid.powers (X i)) = _
  rw [Localization.mk_eq_mk', ← map_pow, mul_comm]
  exact IsLocalization.mk'_spec (ChartLocalization i) G (chartDenominator i ^ d)

/-- On the chart, stability of the equation against the coordinate ratios
forces the Euler wedge into the localized ideal. -/
theorem localized_mem_of_stable (q : Fin N → Fin N → CubicPolynomial N)
    (hs : ∀ i j, q j i = -q i j) (G : CubicPolynomial N) (hG : G.IsHomogeneous d)
    (i j : Fin N)
    (hst : (equation G hG i).val ∣
      LocalizedPoisson.bracket (Submonoid.powers (X i)) (ChartLocalization i) q
        (equation G hG i).val (equation (X j) (isHomogeneous_X ℂ j) i).val) :
    algebraMap (CubicPolynomial N) (ChartLocalization i)
        (eulerWedge1 (gradientContract2 G q) i j) ∈
      Ideal.span ({algebraMap (CubicPolynomial N) (ChartLocalization i) G} : Set _) := by
  let φ := algebraMap (CubicPolynomial N) (ChartLocalization i)
  let B := LocalizedPoisson.bracket (Submonoid.powers (X i)) (ChartLocalization i) q
  let t := φ (X i)
  let f := (equation G hG i).val
  let r := (equation (X j) (isHomogeneous_X ℂ j) i).val
  have hf : t^d * f = φ G := equation_clear G hG i
  have hr : t * r = φ (X j) := by
    simpa only [pow_one] using equation_clear (X j) (isHomogeneous_X ℂ j) i
  have hu : IsUnit (t^d) := (IsLocalization.Away.algebraMap_isUnit (X i : CubicPolynomial N)).pow d
  have hdiv : φ G ∣ B (φ G) r := by
    rw [← hf, hu.mul_left_dvd]
    change f ∣ LocalizedPoisson.bracket _ _ q _ _
    rw [LocalizedPoisson.bracket_mul_left q hs]
    exact dvd_add (dvd_mul_of_dvd_right hst _) (dvd_mul_right _ _)
  have hb (k : Fin N) : B (φ G) (φ (X k)) = φ (gradientContract2 G q k) := by
    simp [B,φ,LocalizedPoisson.bracket_algebraMap,bracketFromCoefficients,
      gradientContract2,Pi.single_apply]
  have hbr := LocalizedPoisson.bracket_mul_right
    (S := Submonoid.powers (X i)) q (φ G) t r
  change B (φ G) (t * r) = t * B (φ G) r + r * B (φ G) t at hbr
  rw [hr,hb] at hbr
  apply Ideal.mem_span_singleton.mpr
  have he : φ (eulerWedge1 (gradientContract2 G q) i j) = t^2 * B (φ G) r := by
    rw [eulerWedge1, map_sub, map_mul, map_mul, ← hr, ← hb i, hbr]
    change t * (t * B (φ G) r + r * B (φ G) t) - t * r * B (φ G) t = _
    ring
  exact he.symm ▸ dvd_mul_of_dvd_right hdiv (t^2)

/-- Two standard opens suffice to clear denominators, including when the
equation is itself a coordinate hyperplane. -/
theorem tangency_of_chart_stability (q : Fin N → Fin N → CubicPolynomial N)
    (hs : ∀ i j, q j i = -q i j) (G : CubicPolynomial N) (hG : G.IsHomogeneous d)
    (hst : ∀ i j, (equation G hG i).val ∣
      LocalizedPoisson.bracket (Submonoid.powers (X i)) (ChartLocalization i) q
        (equation G hG i).val (equation (X j) (isHomogeneous_X ℂ j) i).val) :
    ∀ i j, G ∣ eulerWedge1 (gradientContract2 G q) i j := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [eulerWedge1]
  apply LocalizedPrincipalIdeal.dvd_of_two_localizations i j hij
  · exact localized_mem_of_stable q hs G hG i j (hst i j)
  · have he : eulerWedge1 (gradientContract2 G q) i j =
        -eulerWedge1 (gradientContract2 G q) j i := by unfold eulerWedge1; ring
    rw [he,map_neg]
    exact neg_mem (localized_mem_of_stable q hs G hG j i (hst j i))

open Geometry.HomogeneousBasic

def refinedEquation (G : CubicPolynomial N) (hG : G.IsHomogeneous d) (i : Fin N)
    {g h : CubicPolynomial N} {e : ℕ} (hg : g.IsHomogeneous e) (hx : h = X i*g) :
    HomogeneousLocalization.Away (homogeneousSubmodule (Fin N) ℂ) h :=
  restriction hg hx (equation G hG i)

theorem refinedEquation_clear (G : CubicPolynomial N) (hG : G.IsHomogeneous d) (i : Fin N)
    {g h : CubicPolynomial N} {e : ℕ} (hg : g.IsHomogeneous e) (hx : h = X i*g) :
    (algebraMap (CubicPolynomial N) (Localization.Away h) (X i))^d *
      (refinedEquation G hG i hg hx).val = algebraMap (CubicPolynomial N) (Localization.Away h) G := by
  have ht := congrArg (ambientRestriction hx) (equation_clear G hG i)
  simpa only [refinedEquation,restriction_val,map_mul,map_pow,AlgHom.commutes] using ht

private theorem power_bracket
    (q : Fin N → Fin N → CubicPolynomial N) (hs : ∀ i j, q j i = -q i j)
    {h : CubicPolynomial N} (t z x : Localization.Away h)
    (hz : t*z = LocalizedPoisson.bracket (Submonoid.powers h) (Localization.Away h) q t x)
    (d : ℕ) :
    LocalizedPoisson.bracket (Submonoid.powers h) (Localization.Away h) q (t^d) x =
      d * t^d * z := by
  induction d with
  | zero => simp [LocalizedPoisson.bracket]
  | succ d ih =>
    rw [pow_succ, LocalizedPoisson.bracket_mul_left q hs, ← hz, ih, Nat.cast_succ]
    ring

/-- The multiplier in the bracket of G/X_i^d with any local section lies
in degree zero. The basic open need not itself be a coordinate chart. -/
theorem refinedEquation_bracket
    (q : Fin N → Fin N → CubicPolynomial N) (hq : ∀ i j, (q i j).IsHomogeneous 2)
    (hs : ∀ i j, q j i = -q i j) (G : CubicPolynomial N) (hG : G.IsHomogeneous d)
    (hc : ∀ H, bracketFromCoefficients q G H = 0) (i : Fin N)
    {g h : CubicPolynomial N} {e : ℕ} (hg : g.IsHomogeneous e) (hx : h = X i*g)
    (x : HomogeneousLocalization.Away (homogeneousSubmodule (Fin N) ℂ) h) :
    ∃ z : HomogeneousLocalization.Away (homogeneousSubmodule (Fin N) ℂ) h,
      bracket q hq (by omega : 0 < 1+e) (hx ▸ (isHomogeneous_X ℂ i).mul hg)
        (refinedEquation G hG i hg hx) x = -(d : _) * z * refinedEquation G hG i hg hx := by
  let L := Localization.Away h
  let t : L := algebraMap (CubicPolynomial N) L (X i)
  let E := refinedEquation G hG i hg hx
  obtain ⟨z,hz⟩ := exists_logHamiltonian q hq i hg hx x
  refine ⟨z,?_⟩
  have hE : t^d*E.val = algebraMap (CubicPolynomial N) L G := refinedEquation_clear G hG i hg hx
  have hB := congrArg (fun a : L => LocalizedPoisson.bracket (Submonoid.powers h) L q a x.val) hE
  rw [LocalizedPoisson.bracket_mul_left q hs, power_bracket q hs t z.val x.val hz d,
    LocalizedPoisson.bracket_polynomial_casimir q G hc] at hB
  have hu : IsUnit (t^d) := (isUnit_of_dvd_unit
    (map_dvd (algebraMap (CubicPolynomial N) L) (show (X i : CubicPolynomial N) ∣ h from ⟨g,hx⟩))
    (IsLocalization.Away.algebraMap_isUnit h)).pow d
  apply HomogeneousLocalization.val_injective
  simp only [bracket_val,HomogeneousLocalization.val_mul,HomogeneousLocalization.val_neg,
    HomogeneousLocalization.val_natCast]
  apply hu.mul_left_cancel
  change t^d*LocalizedPoisson.bracket (Submonoid.powers h) L q E.val x.val =
    t^d*(-(d : L)*z.val*E.val)
  linear_combination hB

theorem refinedEquation_stable
    (q : Fin N → Fin N → CubicPolynomial N) (hq : ∀ i j, (q i j).IsHomogeneous 2)
    (hs : ∀ i j, q j i = -q i j) (G : CubicPolynomial N) (hG : G.IsHomogeneous d)
    (hc : ∀ H, bracketFromCoefficients q G H = 0) (i : Fin N)
    {g h : CubicPolynomial N} {e : ℕ} (hg : g.IsHomogeneous e) (hx : h = X i*g)
    (x y : HomogeneousLocalization.Away (homogeneousSubmodule (Fin N) ℂ) h)
    (hy : refinedEquation G hG i hg hx ∣ y) :
    refinedEquation G hG i hg hx ∣
      bracket q hq (by omega : 0 < 1+e) (hx ▸ (isHomogeneous_X ℂ i).mul hg) x y := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨z,hz⟩ := refinedEquation_bracket q hq hs G hG hc i hg hx x
  rw [bracket_leibniz, HomogeneousBasic.bracket_skew q hq hs _ _ x (refinedEquation G hG i hg hx), hz]
  refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ?_ _)
  apply Ideal.mem_span_singleton.mp
  apply neg_mem
  exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)

end NcCubic.Paper.Casimir
