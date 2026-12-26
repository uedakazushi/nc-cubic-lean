/- A triangularization certificate for the two 33-by-33 determinants.
Only transpositions, an ordering of the rows and the row choices are
supplied. All entries tested below are computed from the integer matrix. -/
module

public import NcCubic.PaperMinorData
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

namespace NcCubic.Paper.Nonelliptic
open Kind

/-- The permutation of columns that puts the matched entries on the diagonal. -/
def swaps : Kind → List (Slot × Slot)
  | node =>
    [(0,10), (1,12), (2,13), (3,18), (4,8), (5,24), (6,18),
     (7,13), (8,19), (10,25), (11,12), (12,20), (13,26), (14,21),
     (15,20), (16,27), (17,25), (18,22), (19,28), (20,23), (21,29),
     (22,26), (23,26), (25,28), (26,30), (27,28), (29,31), (31,32)]
  | cusp =>
    [(0,10), (1,12), (2,13), (3,24), (4,8), (5,24), (6,13),
     (7,25), (8,9), (9,12), (10,26), (11,27), (12,27), (13,26),
     (14,28), (15,29), (16,18), (17,25), (18,26), (20,24), (21,24),
     (22,24), (23,27), (25,27), (26,30), (28,30), (29,31), (30,31),
     (31,32)]

def reorder : Kind → Slot → Slot
  | node =>
    ![32, 31, 30, 29, 27, 28, 26, 25, 24, 22, 23,
      21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11,
      10, 9, 8, 6, 7, 5, 4, 3, 2, 1, 0]
  | cusp =>
    ![32, 31, 30, 29, 27, 28, 26, 25, 24, 23, 22,
      21, 20, 19, 17, 18, 16, 15, 14, 13, 12, 11,
      10, 9, 8, 7, 5, 6, 4, 3, 2, 1, 0]

def undo : Kind → Slot → Slot
  | node =>
    ![32, 31, 30, 29, 28, 27, 25, 26, 24, 23, 22,
      21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11,
      9, 10, 8, 7, 6, 4, 5, 3, 2, 1, 0]
  | cusp =>
    ![32, 31, 30, 29, 28, 26, 27, 25, 24, 23, 22,
      21, 20, 19, 18, 17, 16, 14, 15, 13, 12, 11,
      10, 9, 8, 7, 6, 4, 5, 3, 2, 1, 0]

def order (ε : Kind) : Equiv.Perm Slot where
  toFun := reorder ε
  invFun := undo ε
  left_inv := by unfold Function.LeftInverse; cases ε <;> decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; cases ε <;> decide

def pivot (ε : Kind) : Equiv.Perm Slot :=
  ((swaps ε).map (fun p => Equiv.swap p.1 p.2)).prod

theorem pivot_sign (ε : Kind) :
    (Equiv.Perm.sign (pivot ε) : ℤ) = match ε with | node => 1 | cusp => -1 := by
  have h : (swaps ε).all (fun p => decide (p.1 ≠ p.2)) = true := by cases ε <;> decide
  have hs : ∀ g ∈ (swaps ε).map (fun p => Equiv.swap p.1 p.2), Equiv.Perm.IsSwap g := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact ⟨p.1, p.2, of_decide_eq_true (List.all_eq_true.mp h p hp), rfl⟩
  rw [pivot, Equiv.Perm.sign_prod_list_swap hs, List.length_map]
  cases ε <;> decide

def triangular (ε : Kind) : Matrix Slot Slot ℤ :=
  ((minor ε).submatrix id (pivot ε)).submatrix (order ε) (order ε)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem triangular_upper (ε : Kind) : (triangular ε).IsUpperTriangular := by
  have h : ∀ i j : Slot, (if j < i then triangular ε i j else 0) = 0 := by
    cases ε <;> decide +kernel
  intro i j hij
  exact (ite_eq_left (show j < i from hij)).symm.trans (h i j)

set_option maxRecDepth 4000 in
theorem diagonal_product (ε : Kind) :
    (∏ i : Slot, triangular ε i i) =
      match ε with
      | node => 8916100448256
      | cusp => 4565043429507072 := by
  rw [← List.prod_ofFn]
  cases ε <;> decide +kernel

theorem det_minor (ε : Kind) :
    (minor ε).det = match ε with
      | node => 2 ^ 24 * 3 ^ 12
      | cusp => -(2 ^ 33 * 3 ^ 12) := by
  have h := (Matrix.det_of_isUpperTriangular (triangular_upper ε)).trans (diagonal_product ε)
  rw [triangular, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Int.cast_id,
    pivot_sign] at h
  cases ε <;> norm_num at h ⊢
  · exact h
  · exact neg_eq_iff_eq_neg.mp h

theorem det_minor_ne_zero (ε : Kind) : (minor ε).det ≠ 0 := by
  rw [det_minor]
  cases ε <;> norm_num

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem zero_columns (ε : Kind) : ∀ r : Row, matrix ε r 0 = 0 ∧ matrix ε r 31 = 0 := by
  change ∀ r : Col × Index × Index, matrix ε r 0 = 0 ∧ matrix ε r 31 = 0
  cases ε <;> decide +kernel

end NcCubic.Paper.Nonelliptic
