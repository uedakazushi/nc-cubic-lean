/- Division by powers of individual variables and saturation over
arbitrary coefficient rings. -/
module
public import NcCubic.PaperFamilyFibres
public import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A]

def unshift (i : Fin N) (m : ℕ) : Form N A →+ Form N A where
  toFun p := divMonomial p (Finsupp.single i m)
  map_zero' := zero_divMonomial _
  map_add' p q := add_divMonomial p q _

theorem unshift_pow (i : Fin N) (m : ℕ) (p : Form N A) :
    unshift i m (X i ^ m * p) = p := by
  rw [X_pow_eq_monomial]
  exact divMonomial_monomial_mul _ _

theorem unshift_other {i j : Fin N} (hij : i ≠ j) (m n : ℕ) (p : Form N A) :
    unshift i m (X j ^ n * p) = X j ^ n * unshift i m p := by
  rw [X_pow_eq_monomial]
  ext d
  let s := Finsupp.single i m
  let r := Finsupp.single j n
  have he : r ≤ s+d ↔ r ≤ d := by
    simp [s,r,Finsupp.single_le_iff,hij]
  have hd : s+d-r = s + (d-r) := by
    ext k
    by_cases hk : j = k
    · subst k
      simp [s,r,hij]
    · simp [s,r,hk]
  change (monomial r 1 * p).coeff (s+d) = (monomial r 1 * divMonomial p s).coeff d
  simp only [coeff_monomial_mul',he,hd,coeff_divMonomial]

theorem coordinate_cancel (i : Fin N) (m : ℕ) {p q : Form N A}
    (h : X i ^ m * p = X i ^ m * q) : p = q := by
  simpa only [unshift_pow] using congrArg (unshift i m) h

theorem divisibility_saturation (F : Equation N A) (i j : Fin N) (hij : i ≠ j)
    (m n : ℕ) (p : Form N A) (hi : F.form ∣ X i ^ m * p)
    (hj : F.form ∣ X j ^ n * p) : F.form ∣ p := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  have he : X i ^ m * v = X j ^ n * u := by
    apply F.mul_injective (Nat.zero_lt_of_lt i.isLt)
    dsimp only
    rw [mul_left_comm,← hv,mul_left_comm F.form,← hu,mul_left_comm]
  have hh := congrArg (unshift j n) he
  rw [unshift_other hij.symm,unshift_pow] at hh
  refine ⟨unshift j n v,coordinate_cancel i m ?_⟩
  rw [hu,mul_left_comm,hh]

end NcCubic.Paper.Family
