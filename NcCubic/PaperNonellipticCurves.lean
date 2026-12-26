/- The singular plane sections are irreducible. We certify their analytic
types by exact local equations, with their quadratic and cubic parts,
and show that the second plane section has isolated gradient zero. -/
module

public import NcCubic.PaperNonellipticNormal
public import NcCubic.CubicLocus
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial Kind

def singular (ε : Kind) : CubicPolynomial 3 := singularPart ε (X 0) (X 1) (X 2)
def fermat : CubicPolynomial 3 := X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3

theorem singular_homogeneous (ε : Kind) : (singular ε).IsHomogeneous 3 := by
  have hx := isHomogeneous_X ℂ (0 : Fin 3)
  have hy := isHomogeneous_X ℂ (1 : Fin 3)
  have hz := isHomogeneous_X ℂ (2 : Fin 3)
  cases ε with
  | node => exact (((hx.mul hy).mul hz).add (hy.pow 3)).add (hz.pow 3)
  | cusp => exact (hx.mul (hz.pow 2)).add (hy.pow 3)

theorem fermat_homogeneous : fermat.IsHomogeneous 3 := by
  have h (i : Fin 3) := isHomogeneous_X_pow (R := ℂ) i 3
  exact ((h 0).add (h 1)).add (h 2)

theorem fermat_isolated : HasIsolatedGradientZero fermat := by
  intro v h
  funext i
  have he := h i
  fin_cases i <;> norm_num [fermat, pderiv_pow, Pi.single_apply] at he ⊢ <;> exact he

theorem fermat_prime : Prime fermat :=
  CubicLocus.prime_cubic (by simp) fermat_homogeneous fermat_isolated

/-- The only singular point of the projective plane cubic is [1:0:0]. -/
theorem singular_gradient (ε : Kind) (v : CoordinateSpace 3) :
    (∀ i, eval v (pderiv i (singular ε)) = 0) ↔ v 1 = 0 ∧ v 2 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    cases ε <;> norm_num [singular, singularPart, pderiv_pow, Pi.single_apply] at h0 h1 h2
    · rcases h0 with h0 | h0
      · norm_num [h0] at h1
        exact ⟨h1,h0⟩
      · norm_num [h0] at h2
        exact ⟨h0,h2⟩
    · exact ⟨h1,h0⟩
  · rintro ⟨h1,h2⟩ i
    cases ε <;> fin_cases i <;>
      simp [singular, singularPart, h1,h2]

private theorem relPrime_two (i : Fin 2) (f : CubicPolynomial 2)
    (x : CoordinateSpace 2) (hx : x i = 0) (hf : eval x f ≠ 0) :
    IsRelPrime (X i) f := by
  apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨g,rfl⟩
  exact hf (by rw [map_mul, eval_X, hx, zero_mul])

theorem singular_irreducible (ε : Kind) : Irreducible (singular ε) := by
  rw [← MulEquiv.irreducible_iff (finSuccEquiv ℂ 2)]
  have h1 : finSuccEquiv ℂ 2 (X 1) = Polynomial.C (X 0) :=
    finSuccEquiv_X_succ (j := 0)
  have h2 : finSuccEquiv ℂ 2 (X 2) = Polynomial.C (X 1) :=
    finSuccEquiv_X_succ (j := 1)
  cases ε with
  | node =>
    let f : CubicPolynomial 2 := X 0 ^ 3 + X 1 ^ 3
    have h0 : IsRelPrime (X 0) f :=
      relPrime_two 0 f ![0,1] rfl (by norm_num [f])
    have h1' : IsRelPrime (X 1) f :=
      relPrime_two 1 f ![1,0] rfl (by norm_num [f])
    have he : finSuccEquiv ℂ 2 (singular node) =
        Polynomial.C (X 0 * X 1) * Polynomial.X + Polynomial.C f := by
      simp only [singular, singularPart, f, map_add, map_mul, map_pow, finSuccEquiv_X_zero, h1, h2]
      ring
    rw [he]
    exact Polynomial.irreducible_C_mul_X_add_C (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
      (h0.mul_left h1')
  | cusp =>
    have h : IsRelPrime (X 1) (X 0 ^ 3 : CubicPolynomial 2) :=
      relPrime_two 1 _ ![1,0] rfl (by norm_num)
    have he : finSuccEquiv ℂ 2 (singular cusp) =
        Polynomial.C (X 1 ^ 2) * Polynomial.X + Polynomial.C (X 0 ^ 3) := by
      simp only [singular, singularPart, map_add, map_mul, map_pow, finSuccEquiv_X_zero, h1, h2]
      ring
    rw [he]
    exact Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero _ (X_ne_zero _)) h.pow_left

/-- The chart x = 1 centered at the singularity, with coordinates y,z. -/
def localCurve (ε : Kind) : CubicPolynomial 2 :=
  aeval ![1, X 0, X 1] (singular ε)

def quadraticPart : Kind → CubicPolynomial 2
  | node => X 0 * X 1
  | cusp => X 1 ^ 2

def cubicPart : Kind → CubicPolynomial 2
  | node => X 0 ^ 3 + X 1 ^ 3
  | cusp => X 0 ^ 3

theorem local_equation (ε : Kind) : localCurve ε = quadraticPart ε + cubicPart ε := by
  cases ε <;> simp [localCurve, singular, singularPart, quadraticPart, cubicPart, add_assoc]

theorem local_components (ε : Kind) :
    homogeneousComponent 2 (localCurve ε) = quadraticPart ε ∧
    homogeneousComponent 3 (localCurve ε) = cubicPart ε := by
  have hu := isHomogeneous_X ℂ (0 : Fin 2)
  have hv := isHomogeneous_X ℂ (1 : Fin 2)
  have h2 : (quadraticPart ε).IsHomogeneous 2 := by
    cases ε with
    | node => exact hu.mul hv
    | cusp => exact hv.pow 2
  have h3 : (cubicPart ε).IsHomogeneous 3 := by
    cases ε with
    | node => exact (hu.pow 3).add (hv.pow 3)
    | cusp => exact hu.pow 3
  simp [local_equation, homogeneousComponent_of_mem h2, homogeneousComponent_of_mem h3]

/-- The two linear factors of the nodal tangent cone are distinct.
The cuspidal tangent is doubled and does not divide the cubic part. -/
theorem tangent_factors :
    ¬Associated (X 0 : CubicPolynomial 2) (X 1) ∧ ¬ X 1 ∣ cubicPart cusp := by
  constructor
  · intro h
    have hp := relPrime_two 0 (X 1) ![0,1] rfl (by simp)
    exact (X_prime.irreducible.isRelPrime_iff_not_dvd.mp hp) h.dvd
  · exact X_prime.irreducible.isRelPrime_iff_not_dvd.mp
      (relPrime_two 1 _ ![1,0] rfl (by simp [cubicPart]))

end NcCubic.Paper.Nonelliptic
