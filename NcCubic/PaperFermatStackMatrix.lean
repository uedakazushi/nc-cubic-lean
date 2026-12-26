/- The monomial matrices with diagonal entries in μ₃ preserve the
Fermat form. -/
module
public import NcCubic.PaperFermatStackDiagonal
public import NcCubic.PaperFermatStackMonomial

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Family ProjectiveAut MvPolynomial
variable {N : ℕ}

def matrix (z : Diagonal N) (σ : Perm N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = σ j then value (z i) else 0

theorem matrix_apply (z : Diagonal N) (σ : Perm N) (i j : Fin N) :
    matrix z σ i j = if i = σ j then value (z i) else 0 := rfl

theorem matrix_ne (z : Diagonal N) (σ : Perm N) (i j : Fin N) :
    matrix z σ i j ≠ 0 ↔ i = σ j := by
  simp [matrix_apply,value_ne]

theorem matrix_one : matrix (1 : Diagonal N) 1 = 1 := by
  ext i j
  rw [Matrix.one_apply,matrix_apply]
  rfl

theorem matrix_mul (z w : Diagonal N) (σ τ : Perm N) :
    matrix z σ * matrix w τ = matrix (z * move σ w) (σ*τ) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (σ.symm i)]
  · simp only [matrix_apply,Equiv.apply_symm_apply,ite_true,mul_ite,mul_zero,
      Equiv.Perm.mul_apply,Equiv.symm_apply_eq]
    rfl
  · intro k _ hk
    rw [matrix_apply,ite_eq_right (fun h => hk (σ.eq_symm_apply.mpr h.symm)),zero_mul]
  · simp

theorem matrix_inverse (z : Diagonal N) (σ : Perm N) :
    matrix z σ * matrix (move σ⁻¹ z⁻¹) σ⁻¹ = 1 := by
  have he : move σ (move σ⁻¹ z⁻¹) = z⁻¹ := by
    funext i
    exact congrArg z⁻¹ (σ.apply_symm_apply i)
  rw [matrix_mul,he,mul_inv_cancel,mul_inv_cancel,matrix_one]

def linear (z : Diagonal N) (σ : Perm N) : GLN N ℂ :=
  ⟨matrix z σ, matrix (move σ⁻¹ z⁻¹) σ⁻¹,matrix_inverse z σ,
    mul_eq_one_comm.mp (matrix_inverse z σ)⟩

theorem linearForm_matrix (z : Diagonal N) (σ : Perm N) (i : Fin N) :
    linearForm (matrix z σ) i = C (value (z i)) * X (σ.symm i) := by
  rw [linearForm,Finset.sum_eq_single (σ.symm i)]
  · simp [matrix_apply]
  · intro j _ hj
    rw [matrix_apply,ite_eq_right (fun h => hj (σ.eq_symm_apply.mpr h.symm)),map_zero,zero_mul]
  · simp

theorem preserves (z : Diagonal N) (σ : Perm N) :
    (linear z σ,1) ∈ stabilizer (equation N) := by
  rw [mem_stabilizer_iff]
  change aeval (linearForm (matrix z σ)) (cubic N) = C (1 : ℂ) * cubic N
  simp only [cubic,map_sum,map_pow,aeval_X,linearForm_matrix,mul_pow,map_one,one_mul]
  simp only [← map_pow,value_cube,map_one,one_mul]
  exact Equiv.sum_comp σ.symm (fun i => (X i : Form N ℂ)^3)

def normalized (z : Diagonal N) (σ : Perm N) : Aut N :=
  ⟨project (linear z σ,1),⟨_,preserves z σ,rfl⟩⟩

theorem normalized_mul (z w : Diagonal N) (σ τ : Perm N) :
    normalized z σ * normalized w τ = normalized (z * move σ w) (σ*τ) := by
  apply Subtype.ext
  change Matrix.ProjGenLinGroup.mk (linear z σ) * Matrix.ProjGenLinGroup.mk (linear w τ) =
    Matrix.ProjGenLinGroup.mk (linear (z * move σ w) (σ*τ))
  rw [← map_mul]
  exact congrArg Matrix.ProjGenLinGroup.mk (Units.ext (matrix_mul z w σ τ))

end NcCubic.Paper.Fermat.Symmetry
