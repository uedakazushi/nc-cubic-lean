/- A-v66, prop:pg-log. Contracting a wedge of differentials with a
weighted Euler vector, with the first factor distinguished. -/
module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The first column pairs with Euler. Each remaining column pairs
with one of the tangent vectors supplied to the contracted form. -/
def eulerMatrix (w z₀ : K) (z d : I → K) (r : I → K) (M : Matrix I I K) :
    Matrix (Unit ⊕ I) (Unit ⊕ I) K :=
  Matrix.fromBlocks (Matrix.of fun _ _ => w*z₀) (Matrix.of fun _ j => r j)
    (Matrix.of fun i _ => w*d i*z i) M

/-- Here dᵢ is the ratio of the i-th weight to the first weight w.
Rows of this matrix are the logarithmic differentials of the ratios. -/
def logMatrix (z₀ : K) (z d : I → K) (r : I → K) (M : Matrix I I K) :
    Matrix I I K :=
  Matrix.of fun i j => M i j / z i - d i * (r j / z₀)

/-- The Schur complement is exactly the wedge of the logarithmic
differentials. The coefficient w survives in front of the product. -/
theorem det_eulerMatrix (w z₀ : K) (z d : I → K) (r : I → K) (M : Matrix I I K)
    (hz₀ : z₀ ≠ 0) (hz : ∀ i, z i ≠ 0) :
    (eulerMatrix w z₀ z d r M).det =
      w * (z₀ * ∏ i, z i) * (logMatrix z₀ z d r M).det := by
  let B : Matrix Unit I K := Matrix.of fun _ j => r j / z₀
  let C : Matrix I Unit K := Matrix.of fun i _ => d i
  let D : Matrix I I K := Matrix.of fun i j => M i j / z i
  let A : Matrix (Unit ⊕ I) (Unit ⊕ I) K := Matrix.fromBlocks 1 B C D
  let row : Unit ⊕ I → K := Sum.elim (fun _ => z₀) z
  let col : Unit ⊕ I → K := Sum.elim (fun _ => w) (fun _ => 1)
  have he : eulerMatrix w z₀ z d r M =
      Matrix.of fun i j => row i * (Matrix.of (fun i j => col j * A i j)) i j := by
    apply Matrix.ext
    rintro (⟨⟩|i) (⟨⟩|j) <;>
      simp [eulerMatrix,row,col,A,B,C,D, mul_div_cancel₀ _ hz₀, mul_div_cancel₀ _ (hz _)] <;> ring
  have hrow : ∏ i, row i = z₀ * ∏ i, z i := by simp [row,Fintype.prod_sum_type]
  have hcol : ∏ i, col i = w := by simp [col,Fintype.prod_sum_type]
  have hd : D - C * B = logMatrix z₀ z d r M := by
    ext i j
    simp [logMatrix,B,C,D,Matrix.mul_apply]
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, hrow, hcol,
    show A.det = _ from Matrix.det_fromBlocks_one₁₁ B C D, hd]
  ring

end NcCubic.Paper.Log
