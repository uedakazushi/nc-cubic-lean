/- Determinant of the polynomial Hessian and a nonzero value of
its last four-by-four block. -/
module
public import NcCubic.HessianExample
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianExample
open Matrix MvPolynomial

def polynomialMatrix : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => pderiv i (pderiv j form)
def scaled : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => (if i = j then X i else 0) - linear * C (weight i) * C (weight j)

def last : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => (if i = j then X i.succ.succ else 0) - linear

theorem normalized : polynomialMatrix = (6:R) • scaled := by
  ext i j : 1
  exact ddform i j

theorem expand {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (h : ∀ j, j ≠ 0 → A 0 j = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero,Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [h j hj,mul_zero,zero_mul]
  · simp

theorem last_eq : (scaled.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ = last := by
  have hw (i : Fin 4) : weight i.succ.succ = 1 := ite_eq_right (by fin_cases i <;> decide)
  ext i j
  simp [scaled,last,hw]

theorem determinant :
    polynomialMatrix.det = 6^6 * (X 0 * (X 1 * last.det)) := by
  rw [normalized,det_smul,Fintype.card_fin,expand scaled,expand (scaled.submatrix _ _),last_eq]
  · simp [scaled,weight]
  · intro j hj
    have h1 : (1 : Fin 6) ≠ j.succ := fun e => hj (Fin.succ_injective _ e.symm)
    simp [scaled,weight,h1]
  · intro j hj
    simp [scaled,weight,Ne.symm hj]

theorem homogeneous_det : polynomialMatrix.det.IsHomogeneous 6 := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have h := IsHomogeneous.prod Finset.univ (fun i => polynomialMatrix (σ i) i)
    (fun _ => 1) fun _ _ => CubicDifferential.second_derivative_homogeneous homogeneous _ _
  have h' : (∏ i,polynomialMatrix (σ i) i).IsHomogeneous 6 := by simpa using h
  exact (homogeneousSubmodule (Fin 6) ℂ 6).toAddSubgroup.zsmul_mem h' _

def sample (a b : ℂ) (i : Fin 6) : ℂ := if i = 0 then a else if i = 1 then b else 1

theorem eval_last (a b : ℂ) : eval (sample a b) last.det = -15 := by
  let u : Fin 4 → ℂ := fun _ => -4
  let v : Fin 4 → ℂ := fun _ => 1
  have h : (eval (sample a b)).mapMatrix last =
      1 + replicateCol Unit u * replicateRow Unit v := by
    have hx (i : Fin 4) : sample a b i.succ.succ = 1 := by
      fin_cases i <;> norm_num [sample]
    have hl : eval (sample a b) linear = 4 := by norm_num [linear,sample]
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,last,Matrix.of_apply,map_sub,hl]
    simp [apply_ite (eval (sample a b)),hx,one_apply,mul_apply,u,v]
    split <;> norm_num
  rw [RingHom.map_det,h,det_one_add_replicateCol_mul_replicateRow]
  norm_num [u,v,dotProduct,Fin.sum_univ_succ]

theorem det_ne : polynomialMatrix.det ≠ 0 := by
  intro he
  have h := congrArg (eval (sample 1 1)) he
  rw [determinant,map_mul,map_mul,map_mul,eval_last] at h
  norm_num [sample] at h

end NcCubic.Paper.HessianExample
