/- A-v66, eq:pg-fermat-egf, as an identity of formal power series.
The k! correction removes the labels on the k parts. -/
module
public import NcCubic.PaperFermatSplit
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open PowerSeries Finset
open scoped Nat
set_option maxHeartbeats 450000
variable (K : Type*) [Field K] [CharZero K]

namespace Labelled

def block : PowerSeries K := exp K - 1 - X - C (1/2 : K) * X^2

theorem coeff_block (i : ℕ) :
    coeff i (block K) = if 3 ≤ i then 1 / (i.factorial : K) else 0 := by
  rw [block,map_sub,map_sub,map_sub,coeff_exp,coeff_one,coeff_X,coeff_C_mul,coeff_X_pow,
    map_div₀,map_one,map_natCast]
  by_cases h : 3 ≤ i
  · simp [h,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> norm_num [Nat.factorial]

theorem choose_ratio {N i : ℕ} (h : i ≤ N) (x : ℕ) :
    1 / (i.factorial : K) * ((x : K) / ((N - i).factorial : K)) =
      ((N.choose i * x : ℕ) : K) / (N.factorial : K) := by
  have he : (N.choose i : K) * (i.factorial : K) * ((N-i).factorial : K) =
      (N.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hn (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm,Nat.cast_mul,div_eq_div_iff (mul_ne_zero (hn _) (hn _)) (hn _),← he]
  ring

theorem coeff_power (N k : ℕ) :
    coeff N (block K ^ k) = (number N k : K) / N.factorial := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero,coeff_one,number_zero]
    split
    next h => simp [h]
    next => simp
  | succ k ih =>
    rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      number_succ,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [coeff_block,ih]
    split
    · exact choose_ratio K (Nat.le_of_lt_succ (mem_range.mp hi)) _
    · simp

end Labelled

def exponentSeries (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun N => (restrictedStirling N k : K) / N.factorial

theorem egf (k : ℕ) : exponentSeries K k =
    C (1 / (k.factorial : K)) * (exp K - 1 - X - C (1/2 : K) * X^2)^k := by
  ext N
  change coeff N (exponentSeries K k) =
    coeff N (C (1 / (k.factorial : K)) * Labelled.block K ^ k)
  rw [exponentSeries,coeff_mk,coeff_C_mul,Labelled.coeff_power,Labelled.labelled_count,
    Nat.cast_mul,← mul_div_assoc,← mul_assoc,mul_right_comm,one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),one_mul]

end NcCubic.Paper.Fermat
