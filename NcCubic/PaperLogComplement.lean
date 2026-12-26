/- The passive components of the differentials disappear after wedging
with all passive coordinate differentials, independently of rank. -/
module
public import NcCubic.PaperLogBlock

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {k m : ℕ}

abbrev Base (k m : ℕ) := Fin m ⊕ Fin k

/-- Ordered coordinates of the map of affine cones underlying Φ. -/
def system (f : Potentials k m) : Base k m → Poly k m :=
  Sum.elim (fun j => X (.inr j)) (part f)

def centralJacobian (f : Potentials k m) (x : Space k m) : Matrix (Fin k) (Fin m) ℂ :=
  Matrix.of fun s i => eval x (pderiv (.inr i) (part f s))

theorem differential_part {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x v : Space k m) (s : Fin k) :
    differential (part f s) x v =
      grad F x s ⬝ᵥ block v s + ∑ i, centralJacobian f x s i * v (.inr i) := by
  rw [differential_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [dotProduct, grad_eq hsum, block, centralJacobian]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro i _
    rw [show pderiv (Sum.inl (t,i)) (part f s) = 0 from
      JacobianBlocks.block_independent t s ht i (f s), map_zero, zero_mul]
  · simp

def complementary (A : Fin k → Triple) (v : Base k m → Space k m) :
    Matrix (Base k m) (Base k m) ℂ :=
  Matrix.of fun i j => Sum.elim (fun l => v j (.inr l)) (fun s => A s ⬝ᵥ block (v j) s) i

theorem dWedge_system {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (v : Base k m → Space k m) :
    dWedge (system f) x v = (complementary (grad F x) v).det := by
  let L : Matrix (Base k m) (Base k m) ℂ :=
    Matrix.fromBlocks 1 0 (centralJacobian f x) 1
  have hL : L.det = 1 := by simp [L]
  rw [dWedge_apply, ← one_mul (complementary _ _).det, ← hL, ← Matrix.det_mul]
  congr 1
  ext i j
  cases i with
  | inl i =>
    simp [L,system,differential_X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      complementary]
  | inr s =>
    simp [L,system,differential_part hsum, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply,complementary,add_comm]

theorem dWedge_system_singular {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (v : Base k m → Space k m)
    (s : Fin k) (h : grad F x s = 0) : dWedge (system f) x v = 0 := by
  rw [dWedge_system hsum]
  exact Matrix.det_eq_zero_of_row_eq_zero (.inr s) (fun j => by simp [complementary,h])

end NcCubic.Paper.Log
