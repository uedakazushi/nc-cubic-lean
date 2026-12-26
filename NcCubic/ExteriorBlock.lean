/- Arithmetic of a single homogeneous Jacobian bivector over a commutative ring. -/
module
public import NcCubic.ExteriorSplit
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open Module ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (v : Fin 3 → M) (a : Fin 3 → R)

theorem pair_commute (x y : M) (z : Ext R M) :
    Commute (ι R x * ι R y) z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι t =>
    show _ * _ = _ * _
    rw [mul_assoc, anti y t, mul_neg, anti_tail x t, neg_neg]
  | mul _ _ h₁ h₂ => exact h₁.mul_right h₂
  | add _ _ h₁ h₂ => exact h₁.add_right h₂

theorem biv_commute (x : Ext R M) : Commute (biv v a) x := by
  show biv v a * x = x * biv v a
  simp only [biv, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (pair_commute _ _ x).eq]

theorem coord_biv (i : Fin 3) : ι R (v i) * biv v a = a i • vol v := by
  unfold biv vol
  simp only [mul_add, mul_smul_comm]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, double]
    rw [anti_tail (v 0) (v 2), ι_sq_zero, mul_zero, neg_zero, smul_zero, add_zero, smul_zero, add_zero]
  · simp only [Fin.isValue, Fin.reduceFinMk, double, smul_zero, zero_add]
    rw [anti_tail (v 1) (v 0), ι_sq_zero, mul_zero, neg_zero, smul_zero, add_zero,
      anti (v 2) (v 0), mul_neg, anti_tail (v 1) (v 0), neg_neg]
  · simp only [Fin.isValue, Fin.reduceFinMk, double, smul_zero, add_zero]
    rw [anti_tail (v 2) (v 1), ι_sq_zero, mul_zero, neg_zero, smul_zero, zero_add,
      anti_tail (v 2) (v 0), anti (v 2) (v 1), mul_neg, neg_neg]

theorem coord_vol (i : Fin 3) : ι R (v i) * (vol v : Ext R M) = 0 := by
  unfold vol
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta]
  · exact double _ _
  · rw [anti_tail (v 1) (v 0), double, mul_zero, neg_zero]
  · rw [anti_tail (v 2) (v 0), anti_tail (v 2) (v 1), ι_sq_zero, mul_zero, neg_zero, mul_zero, neg_zero]

theorem biv_square : biv v a * biv v a = 0 := by
  conv => lhs; lhs; unfold biv
  simp only [add_mul, smul_mul_assoc, mul_assoc, coord_biv, mul_smul_comm, coord_vol,
    smul_zero, add_zero]

theorem contract_biv_other (d : Dual R M) (hd : ∀ i, d (v i) = 0) (x : Ext R M) :
    contract d (biv v a * x) = biv v a * contract d x := by
  simp only [biv, add_mul, smul_mul_assoc, mul_assoc, map_add, map_smul, contract_mul,
    hd, zero_smul, zero_sub, mul_neg, neg_neg]

theorem pow_add_biv (p : Ext R M) (j : ℕ) :
    (biv v a + p) ^ (j+1) = p ^ (j+1) + (↑(j+1) : R) • (biv v a * p ^ j) := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    rw [pow_succ' (biv v a + p), ih, mul_add, add_mul, mul_smul_comm, add_mul,
      ← mul_assoc (biv v a), biv_square, zero_mul, zero_add, ← mul_assoc p,
      ← (biv_commute v a p).eq, mul_assoc, ← pow_succ', ← pow_succ']
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

end NcCubic.Degeneracy
