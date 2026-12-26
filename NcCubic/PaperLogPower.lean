/- The highest power of a sum of decomposable bivectors in the actual
exterior algebra. The ordered product keeps the factor k! explicit. -/
module
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open ExteriorAlgebra
variable {k : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

section
variable {R : Type} [Ring R]

theorem pow_sq_zero {a b : R} (ha : a * a = 0) (hc : Commute a b) (n : ℕ) :
    (a+b)^(n+1) = b^(n+1) + (n+1) • (a * b^n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ' (a+b), ih, mul_add, add_mul, mul_smul_comm, add_mul, ← mul_assoc a a,
      ha, zero_mul, zero_add, ← mul_assoc b a, ← hc.eq, mul_assoc a b, ← pow_succ',
      ← pow_succ' b n, succ_nsmul _ (n+1)]
    ac_rfl

theorem pow_sum_sq_zero (q : Fin k → R) (hz : ∀ i, q i * q i = 0)
    (hc : ∀ i j, Commute (q i) (q j)) :
    (∑ i, q i)^k = k.factorial • (List.ofFn q).prod ∧ (∑ i, q i)^(k+1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hp,hn⟩ := ih (fun i => q i.succ) (fun i => hz i.succ)
      (fun i j => hc i.succ j.succ)
    have h := Commute.sum_right Finset.univ (fun i : Fin k => q i.succ) (q 0)
      (fun i _ => hc _ _)
    rw [Fin.sum_univ_succ, pow_sq_zero (hz 0) h k, pow_sq_zero (hz 0) h (k+1), hn,
      pow_succ _ (k+1), hn, hp, List.ofFn_succ, List.prod_cons, Nat.factorial_succ,
      mul_smul, mul_smul_comm]
    simp

end

theorem pair_sq_zero (v : Fin 2 → V) :
    ιMulti ℂ 2 v * ιMulti ℂ 2 v = 0 := by
  rw [ιMulti_mul_ιMulti]
  apply AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 2) _ (by decide)
  rfl

theorem pair_commute (v w : Fin 2 → V) :
    Commute (ιMulti ℂ 2 v) (ιMulti ℂ 2 w) := by
  have h := ιMulti_mul_ιMulti_anticomm ℂ v w
  rw [show (-1 : ℤˣ) ^ (2 * 2) = 1 by decide, one_smul] at h
  exact h

theorem power (v : Fin k → Fin 2 → V) :
    (∑ i, ιMulti ℂ 2 (v i))^k = k.factorial •
      ιMulti ℂ (k*2) (fun l => v (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2) := by
  rw [(pow_sum_sq_zero _ (fun i => pair_sq_zero (v i))
      (fun i j => pair_commute (v i) (v j))).1, ιMulti_apply, List.ofFn_mul,
    List.prod_flatten, List.map_ofFn]
  apply congrArg (_ • ·)
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [ιMulti_apply]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  have he (h : i.val * 2 + j.val < k * 2) :
      (⟨i.val * 2 + j.val,h⟩ : Fin (k*2)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * 2 + j.val = j.val + 2 * i.val
    ac_rfl
  rw [he, Equiv.symm_apply_apply]

end NcCubic.Paper.Log
