/- The Schouten bracket of two bivectors, in the sign convention of A-v66. -/
module
public import NcCubic.Divergence

@[expose] public noncomputable section
namespace NcCubic.Paper.Schouten
open MvPolynomial JacobiCriterion

/-- The (2,2) Schouten bracket evaluated on three functions.  Both cyclic
sums have a plus sign, as the shifted degrees of the two inputs are odd. -/
def eval {R : Type*} [Add R] (B D : R → R → R) (a b c : R) : R :=
  (B a (D b c) + B b (D c a) + B c (D a b)) +
  (D a (B b c) + D b (B c a) + D c (B a b))

theorem eval_symmetric {R : Type*} [AddCommSemigroup R] (B D : R → R → R) (a b c : R) :
    eval B D a b c = eval D B a b c := add_comm _ _

theorem eval_self_zero_iff {R : Type*} [CommRing R] (h : IsUnit (2 : R))
    (B : R → R → R) (a b c : R) :
    eval B B a b c = 0 ↔ B a (B b c) + B b (B c a) + B c (B a b) = 0 := by
  unfold eval
  rw [← two_mul]
  constructor
  · intro hz
    apply h.mul_left_cancel
    rwa [mul_zero]
  · intro hz
    rw [hz, mul_zero]

variable {N : ℕ} (q r : Fin N → Fin N → CubicPolynomial N)

/-- Polynomial coefficients with the ordered wedge convention for indices.
For skew inputs these are the components of the alternating triderivation. -/
def coefficients (i j k : Fin N) : CubicPolynomial N :=
  (∑ a, (q i a * pderiv a (r j k) + q j a * pderiv a (r k i) +
    q k a * pderiv a (r i j))) +
  (∑ a, (r i a * pderiv a (q j k) + r j a * pderiv a (q k i) +
    r k a * pderiv a (q i j)))

theorem coefficients_eq_eval (i j k : Fin N) :
    coefficients q r i j k =
      eval (bracketFromCoefficients q) (bracketFromCoefficients r) (X i) (X j) (X k) := by
  simp only [eval, bracket_coordinates]
  simp only [bracket_coordinate_left, coefficients,
    Finset.sum_add_distrib]

/-- Polarization also realizes this mixed bracket as the linear term of
the Jacobi equation at a fixed bivector. -/
theorem coefficients_eq_polarization (i j k : Fin N) :
    coefficients q r i j k =
      jacobiArray (q + r) i j k - jacobiArray q i j k - jacobiArray r i j k := by
  unfold coefficients jacobiArray
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [Pi.add_apply, map_add]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The factor of two in equation (pg-jacobiator-coefficients). -/
theorem coefficients_self (i j k : Fin N) :
    coefficients q q i j k = 2 * jacobiArray q i j k := (two_mul _).symm

/-- The literal coordinate self-bracket detects Jacobi on *all* polynomials. -/
theorem self_eq_zero_iff (hq : ∀ i j, q j i = -q i j) :
    coefficients q q = 0 ↔ SatisfiesJacobi (bracketFromCoefficients q) := by
  rw [satisfiesJacobi_iff_coordinates q hq]
  constructor
  · intro h i j k
    have h0 : coefficients q q i j k = 0 := congrFun (congrFun (congrFun h i) j) k
    rw [coefficients_self] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  · intro h
    funext i j k
    rw [coefficients_self, jacobiArray, h, mul_zero]
    rfl

end NcCubic.Paper.Schouten
