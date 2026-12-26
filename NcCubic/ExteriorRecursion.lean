/- Exterior powers of a sum of ternary Jacobian bivectors. -/
module
public import NcCubic.ExteriorBlock
public import NcCubic.ExteriorCriteria
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open Module ExteriorAlgebra

variable {R : Type*} [CommRing R] {k m : ℕ}
variable (s : Fin k)

def direction (i : Fin 3) : Point k m R := Pi.single (.inl (s,i)) 1
def covector (i : Fin 3) : Dual R (Point k m R) := LinearMap.proj (.inl (s,i))

theorem delta (i j : Fin 3) :
    covector (m := m) (R := R) s i (direction s j) = if i = j then 1 else 0 := by
  simp [covector, direction, Pi.single_apply]

variable (A : Array k R) (S : Finset (Fin k)) (j : ℕ) (x : Point k m R)

def sumBiv (m : ℕ) (A : Array k R) (S : Finset (Fin k)) : Ext R (Point k m R) :=
  ∑ t ∈ S, biv (direction t) (A t)

theorem sumBiv_insert (hs : s ∉ S) :
    sumBiv m A (insert s S) = biv (direction s) (A s) + sumBiv m A S := by
  rw [sumBiv, sumBiv, Finset.sum_insert hs]

theorem contract_sumBiv_mul (hs : s ∉ S) (i : Fin 3) (w : Ext R (Point k m R)) :
    contract (covector s i) (sumBiv m A S * w) = sumBiv m A S * contract (covector s i) w := by
  rw [sumBiv, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t ht => contract_biv_other _ _ _ (fun l => ?_) _)
  have h : s ≠ t := by rintro rfl; exact hs ht
  simp [covector, direction, h]

theorem contract_sumBiv_pow (hs : s ∉ S) (i : Fin 3) :
    contract (covector s i) (sumBiv m A S ^ j) = 0 := by
  induction j with
  | zero => rw [pow_zero, contract_one]
  | succ j ih => rw [pow_succ', contract_sumBiv_mul s A S hs, ih, mul_zero]

theorem contract_omitted (hs : s ∉ S) (i : Fin 3) :
    contract (covector s i) (ι R (omitBlock x s) * sumBiv m A S ^ j) = 0 := by
  rw [contract_mul, contract_sumBiv_pow s A S j hs,
    show covector s i (omitBlock x s) = 0 from omit_self x s i]
  simp

theorem expand_point :
    x = omitBlock x s + (x (.inl (s,0)) • direction s 0 +
      x (.inl (s,1)) • direction s 1 + x (.inl (s,2)) • direction s 2) := by
  ext l
  rcases l with ⟨t,i⟩ | i
  · by_cases h : t = s
    · subst t; fin_cases i <;> simp [direction]
    · simp [direction, h]
  · simp [direction]

theorem expand_point_mul (w : Ext R (Point k m R)) :
    ι R x * w = ι R (omitBlock x s) * w +
      (ι R (direction s 0) * (x (.inl (s,0)) • w) +
       ι R (direction s 1) * (x (.inl (s,1)) • w) +
       ι R (direction s 2) * (x (.inl (s,2)) • w)) := by
  conv => lhs; lhs; rw [expand_point s x]
  simp only [map_add, map_smul, add_mul, smul_mul_assoc, mul_smul_comm]

theorem euler_biv :
    ι R x * biv (direction s) (A s) =
      biv (direction s) (A s) * ι R (omitBlock x s) + radial A x s • vol (direction s) := by
  rw [expand_point_mul s, (biv_commute _ _ _).eq, radial, Fin.sum_univ_three]
  simp only [mul_smul_comm, coord_biv, smul_smul, add_smul]

theorem unit_cancel {r : R} (hr : IsUnit r) {M : Type*} [AddCommGroup M] [Module R M] (z : M) :
    r • z = 0 ↔ z = 0 := by
  obtain ⟨u,rfl⟩ := hr
  constructor
  · intro h
    have e := congrArg (fun y : M => (↑u⁻¹ : R) • y) h
    simpa only [smul_smul, Units.inv_mul, one_smul, smul_zero] using e
  · rintro rfl; exact smul_zero _

theorem pow_criterion_insert (hs : s ∉ S) (c : R)
    (hj : IsUnit ((↑(j+1)) : R)) :
    c • sumBiv m A (insert s S) ^ (j+1) = 0 ↔
    c • sumBiv m A S ^ (j+1) = 0 ∧
    ∀ i, (A s i * c) • sumBiv m A S ^ j = 0 := by
  let z (i) := ((↑(j+1)) : R) • ((A s i * c) • sumBiv m A S ^ j)
  have h := split_block (covector s) (direction s) (delta s)
    (c • sumBiv m A S ^ (j+1)) 0 z 0
    (by intro i; rw [map_smul, contract_sumBiv_pow s A S _ hs, smul_zero])
    (by simp)
    (by intro i l; simp only [z, map_smul, contract_sumBiv_pow s A S _ hs, smul_zero])
    (by simp)
  simp only [Pi.zero_apply, mul_zero, add_zero, implies_true, and_true, true_and, z,
    unit_cancel hj] at h
  rw [← h, sumBiv_insert s A S hs, pow_add_biv]
  simp only [biv, smul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc, mul_left_comm, mul_comm]


/-- On adding a block, the four exterior degrees split the vanishing
condition into one Euler term on the remaining blocks, the coordinates
of the new block, the three partials, and the radial contraction. -/
theorem euler_criterion_insert (hs : s ∉ S) (hj : IsUnit ((↑(j+1)) : R)) :
    ι R x * sumBiv m A (insert s S) ^ (j+1) = 0 ↔
      ι R (omitBlock x s) * sumBiv m A S ^ (j+1) = 0 ∧
      (∀ i, x (.inl (s,i)) • sumBiv m A S ^ (j+1) = 0) ∧
      (∀ i, ι R (A s i • omitBlock x s) * sumBiv m A S ^ j = 0) ∧
      radial A x s • sumBiv m A S ^ j = 0 := by
  let r : R := ↑(j+1)
  let y (i) := x (.inl (s,i)) • sumBiv m A S ^ (j+1)
  let z (i) := r • (ι R (A s i • omitBlock x s) * sumBiv m A S ^ j)
  let w := r • (radial A x s • sumBiv m A S ^ j)
  have hy (i l) : contract (covector s i) (y l) = 0 := by
    unfold y
    rw [map_smul, contract_sumBiv_pow s A S (j+1) hs, smul_zero]
  have hz (i l) : contract (covector s i) (z l) = 0 := by
    unfold z
    rw [map_smul, map_smul, smul_mul_assoc, map_smul, contract_omitted s A S j x hs, smul_zero, smul_zero]
  have hw (i) : contract (covector s i) w = 0 := by
    unfold w
    rw [map_smul, map_smul, contract_sumBiv_pow s A S j hs, smul_zero, smul_zero]
  have h := split_block (covector s) (direction s) (delta s)
    (ι R (omitBlock x s) * sumBiv m A S ^ (j+1)) y z w
    (contract_omitted s A S (j+1) x hs) hy hz hw
  simp only [z,w,r,y,unit_cancel hj] at h
  refine Iff.trans ?_ h
  rw [sumBiv_insert s A S hs, pow_add_biv, mul_add, expand_point_mul s,
    mul_smul_comm _ (ι R x), ← mul_assoc (ι R x), euler_biv, add_mul, smul_add]
  simp only [biv, smul_add, add_mul, map_smul, smul_mul_assoc, mul_smul_comm, mul_assoc, add_assoc]

theorem pow_criterion (m : ℕ) (hu : ∀ n : ℕ, IsUnit ((↑(n+1)) : R)) (c : R) :
    c • sumBiv m A S ^ j = 0 ↔ factors A S j c := by
  induction S using Finset.induction_on generalizing j c with
  | empty =>
    cases j with
    | zero => rw [pow_zero, ← Algebra.algebraMap_eq_smul_one, algebraMap_eq_zero_iff, factors_zero]
    | succ j => simp [sumBiv]
  | @insert s S hs ih =>
    cases j with
    | zero => rw [pow_zero, ← Algebra.algebraMap_eq_smul_one, algebraMap_eq_zero_iff, factors_zero]
    | succ j =>
      rw [pow_criterion_insert s A S j hs c (hu _), factors_insert A S j c hs]
      simp only [ih]

theorem euler_criterion (hu : ∀ n : ℕ, IsUnit ((↑(n+1)) : R)) :
    ι R x * sumBiv m A S ^ j = 0 ↔ conditions A S j x := by
  induction S using Finset.induction_on generalizing j x with
  | empty =>
    cases j with
    | zero => rw [pow_zero, mul_one, ι_eq_zero_iff, conditions_zero]
    | succ j => simp [sumBiv]
  | @insert s S hs ih =>
    cases j with
    | zero => rw [pow_zero, mul_one, ι_eq_zero_iff, conditions_zero]
    | succ j =>
      rw [euler_criterion_insert s A S j x hs (hu _), conditions_insert A S j x s hs]
      simp only [ih, pow_criterion A S _ m hu]

end NcCubic.Degeneracy
