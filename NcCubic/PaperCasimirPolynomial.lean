/- A-v66, prop:pg-casimir. Removing the radial part of a tangent
Hamiltonian field directly by contraction with the cubic differential. -/
module
public import NcCubic.Geometry.TangentRepresentative
public import NcCubic.Geometry.LocalChartHamiltonian
public import NcCubic.Geometry.HomogeneousDivision
public import NcCubic.GradientRegularity
public import Mathlib.RingTheory.Multiplicity

@[expose] public noncomputable section
namespace NcCubic.Paper.Casimir
open MvPolynomial Geometry
variable {N : ℕ}

/-- Casimir on the affine cone, tested against all polynomials. -/
def Central (F : CubicPolynomial N) (P : Trivector N) (G : CubicPolynomial N) : Prop :=
  ∀ H, bracketFromCoefficients (contractionCoefficients F P) G H = 0

theorem central_iff (F : CubicPolynomial N) (P : Trivector N) (G : CubicPolynomial N) :
    Central F P G ↔ ∀ j, gradientContract2 G (contractionCoefficients F P) j = 0 := by
  constructor
  · intro h j
    simpa [bracketFromCoefficients, gradientContract2, pderiv_X, Pi.single_apply] using h (X j)
  · intro h H
    unfold bracketFromCoefficients
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left (h j) _

private theorem unit_natCast (N m : ℕ) (hm : m ≠ 0) : IsUnit (m : CubicPolynomial N) := by
  have hu : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)
  simpa only [map_natCast] using hu.map (C : ℂ →+* CubicPolynomial N)

/-- In characteristic zero a derivation annihilating F preserves each
prime factor of F, including a factor of multiplicity greater than one. -/
theorem dvd_deriv_of_dvd (D : Derivation ℂ (CubicPolynomial N) (CubicPolynomial N))
    {F G : CubicPolynomial N} (hF : F ≠ 0) (hG : Irreducible G) (h : G ∣ F)
    (hD : D F = 0) : G ∣ D G := by
  obtain ⟨R,hFR,hR⟩ :=
    (FiniteMultiplicity.of_not_isUnit hG.not_isUnit hF).exists_eq_pow_mul_and_not_dvd
  obtain ⟨k,hk⟩ : ∃ k, multiplicity G F = k + 1 := by
    cases hm : multiplicity G F with
    | zero =>
      rw [hm, pow_zero, one_mul] at hFR
      exact False.elim (hR (hFR ▸ h))
    | succ k => exact ⟨k,rfl⟩
  rw [hk] at hFR
  rw [hFR, Derivation.leibniz, Derivation.leibniz_pow] at hD
  simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul] at hD
  have hz : G * D R + ↑(k+1 : ℕ) * (R * D G) = 0 := by
    apply (mul_eq_zero.mp (show G^k * (G * D R + ↑(k+1 : ℕ) * (R * D G)) = 0 from
      (by rw [pow_succ] at hD; convert hD using 1; ring))).resolve_left (pow_ne_zero k hG.ne_zero)
  have hm : G ∣ ↑(k+1 : ℕ) * (R * D G) := by
    rw [eq_neg_of_add_eq_zero_right hz]
    exact dvd_neg.mpr (dvd_mul_right G _)
  exact (hG.prime.dvd_or_dvd ((unit_natCast N (k+1) (by omega)).dvd_mul_left.mp hm)).resolve_left hR

/-- The horizontal identity kills the radial term without a choice of lift
of a section of 𝒪_Y(d). Divisibility by F is treated independently. -/
theorem dvd_hamiltonian (F : CubicPolynomial N) (P : Trivector N)
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (G : CubicPolynomial N) (hirr : Irreducible G)
    (ht : ∀ i j, G ∣ eulerWedge1 (gradientContract2 G (contractionCoefficients F P)) i j)
    (j : Fin N) : G ∣ gradientContract2 G (contractionCoefficients F P) j := by
  let q := contractionCoefficients F P
  let Y := gradientContract2 G q
  by_cases hgf : G ∣ F
  · have hd := dvd_deriv_of_dvd (polynomialHamiltonian F P (X j)) hF0 hirr hgf
      (polynomialHamiltonian_potential F P (X j))
    rw [polynomialHamiltonian_apply, bracket_skew _ (contraction_skew F P), dvd_neg] at hd
    simpa [bracketFromCoefficients, gradientContract2, pderiv_X, Pi.single_apply] using hd
  have hY : vectorDerivative F Y = 0 := by
    have h : bracketFromCoefficients q G F = 0 := by
      rw [bracket_skew _ (contraction_skew F P), contraction_potential_casimir, neg_zero]
    unfold bracketFromCoefficients at h
    rw [Finset.sum_comm] at h
    simp only [← Finset.sum_mul] at h
    exact h
  have hd : G ∣ gradientContract2 F (eulerWedge1 Y) j :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (ht i j) _
  rw [gradientContract2_eulerWedge F hF Y j, hY, zero_mul, sub_zero, mul_assoc] at hd
  have hu : IsUnit (3 : CubicPolynomial N) := by simpa using unit_natCast N 3 (by decide)
  exact (hirr.prime.dvd_or_dvd (hu.dvd_mul_left.mp hd)).resolve_left hgf

theorem degree_pos {G : CubicPolynomial N} {d : ℕ}
    (hG : G.IsHomogeneous d) (hirr : Irreducible G) : 0 < d := by
  by_contra! h
  have hz : d = 0 := by omega
  subst d
  have he : C (G.coeff 0) = G := by
    rw [← homogeneousComponent_zero, homogeneousComponent_eq_self hG]
  have hn : G.coeff 0 ≠ 0 := by
    intro h0
    apply hirr.ne_zero
    rw [← he, h0, map_zero]
  apply hirr.not_isUnit
  rw [← he]
  exact (isUnit_iff_ne_zero.mpr hn).map C

/-- For an irreducible homogeneous equation, a Hamiltonian tangent modulo
the Euler direction vanishes: after division its coefficients have degree
one and form a syzygy of the cubic gradient. -/
theorem central_of_tangency (F : CubicPolynomial N) (P : Trivector N)
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F)
    (G : CubicPolynomial N) {d : ℕ} (hG : G.IsHomogeneous d) (hirr : Irreducible G)
    (ht : ∀ i j, G ∣ eulerWedge1 (gradientContract2 G (contractionCoefficients F P)) i j) :
    Central F P G := by
  let q := contractionCoefficients F P
  let Y := gradientContract2 G q
  have hd := degree_pos hG hirr
  have hy (j : Fin N) : (Y j).IsHomogeneous (d + 1) := by
    apply IsHomogeneous.sum
    intro i _
    rw [show d + 1 = 2 + (d - 1) by omega]
    exact (contractionCoefficients_isHomogeneous F P hF i j).mul hG.pderiv
  choose B hB using dvd_hamiltonian F P hF0 hF G hirr ht
  let A := fun j => homogeneousComponent 1 (B j)
  have hA (j : Fin N) : Y j = G * A j := by
    have he := congrArg (homogeneousComponent (d + 1)) (hB j)
    rw [homogeneousComponent_mul_homogeneous_left (b := 1) (B j) hG] at he
    exact (homogeneousComponent_eq_self (hy j)).symm.trans he
  have hlin (j) : (A j).totalDegree ≤ 1 :=
    (homogeneousComponent_mem 1 (B j)).totalDegree_le
  have hs : ∑ j, A j * pderiv j F = 0 := by
    have hn : bracketFromCoefficients q G F = 0 := by
      rw [bracket_skew _ (contraction_skew F P), contraction_potential_casimir, neg_zero]
    unfold bracketFromCoefficients at hn
    rw [Finset.sum_comm] at hn
    simp only [← Finset.sum_mul] at hn
    change ∑ j, Y j * pderiv j F = 0 at hn
    simp only [hA, mul_assoc, ← Finset.mul_sum] at hn
    exact (mul_eq_zero.mp hn).resolve_left hirr.ne_zero
  have hv := GradientRegularity.cubic_linear_syzygy_zero F hF hgrad A hlin hs
  apply (central_iff F P G).mpr
  intro j
  exact (hA j).trans (by rw [hv, Pi.zero_apply, mul_zero])

end NcCubic.Paper.Casimir
