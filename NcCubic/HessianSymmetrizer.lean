/- All simultaneous symmetrizers of the six Hessian matrices.
The computation takes place over the complex numbers. -/
module
public import NcCubic.HessianExample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianExample
open MvPolynomial Matrix HessianProjector
set_option maxHeartbeats 1000000
abbrev Mat := Matrix (Fin 6) (Fin 6) ℂ

def mass (T : Mat) (j : Fin 6) : ℂ := ∑ a, weight a * T a j

def entry (T : Mat) (p : CoordinateSpace 6) (i j : Fin 6) :=
  p i * T i j - eval p linear * weight i * mass T j

theorem product_entry (T : Mat) (p : CoordinateSpace 6) (i j : Fin 6) :
    (Hess form p * T) i j = 6 * entry T p i j := by
  rw [Matrix.mul_apply]
  simp only [Hess,Matrix.of_apply,ddform,map_mul,map_ofNat,map_sub,apply_ite (eval p),
    eval_C,eval_X,map_zero, mul_assoc,sub_mul,ite_mul,zero_mul,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [entry,mass,mul_assoc,Finset.mul_sum]

theorem algebra_iff (T : Mat) :
    T ∈ HessianProjector.Algebra form ↔ ∀ p i j, entry T p i j = entry T p j i := by
  have ht (p) : (Hess form p).transpose = Hess form p := by
    ext i j
    rw [Hess,transpose_apply,Matrix.of_apply,Matrix.of_apply,pderiv_comm]
  simp only [HessianProjector.Algebra, Set.mem_ofPred_eq]
  apply forall_congr'
  intro p
  rw [show T.transpose * Hess form p = (Hess form p * T).transpose by
    rw [transpose_mul, ht], ← Matrix.ext_iff]
  simp only [transpose_apply,product_entry,mul_right_inj' (by norm_num : (6:ℂ) ≠ 0)]

theorem on_axis (k : Fin 6) : eval (Pi.single k 1) linear = weight k := by
  fin_cases k <;> norm_num [linear,weight,Pi.single_apply]

variable {T : Mat}

theorem equation (h : T ∈ HessianProjector.Algebra form) (k i j : Fin 6) :
    (if i = k then 1 else (0 : ℂ)) * T i j - weight k * weight i * mass T j =
    (if j = k then 1 else (0 : ℂ)) * T j i - weight k * weight j * mass T i := by
  simpa only [entry,on_axis,Pi.single_apply] using (algebra_iff T).mp h (Pi.single k 1) i j

theorem compare_mass (h : T ∈ HessianProjector.Algebra form) (i j : Fin 6) :
    weight i * mass T j = weight j * mass T i := by
  obtain ⟨k,hk,hi,hj⟩ : ∃ k : Fin 6, weight k = 1 ∧ i ≠ k ∧ j ≠ k := by
    by_cases h2 : i ≠ 2 ∧ j ≠ 2
    · exact ⟨2,ite_eq_right (by decide),h2⟩
    by_cases h3 : i ≠ 3 ∧ j ≠ 3
    · exact ⟨3,ite_eq_right (by decide),h3⟩
    exact ⟨4,ite_eq_right (by decide),by omega,by omega⟩
  simpa [hi,hj,hk] using equation h k i j

theorem off (h : T ∈ HessianProjector.Algebra form) (i j : Fin 6) (hij : i ≠ j) :
    T i j = 0 := by
  have he := equation h i i j
  rw [ite_eq_left rfl,ite_eq_right (Ne.symm hij),one_mul,zero_mul,
    mul_assoc,compare_mass h i j,← mul_assoc] at he
  linear_combination he

theorem mass_diag (h : T ∈ HessianProjector.Algebra form) (i : Fin 6) : mass T i = weight i * T i i := by
  apply Finset.sum_eq_single i
  · exact fun j _ hj => by rw [off h j i hj,mul_zero]
  · simp

def values (a b c : ℂ) (i : Fin 6) := if i = 0 then a else if i = 1 then b else c
def diag (a b c : ℂ) : Mat := Matrix.diagonal (values a b c)

theorem symmetrizers :
    HessianProjector.Algebra form = {T | ∃ a b c, T = diag a b c} := by
  ext T
  constructor
  · intro h
    refine ⟨T 0 0,T 1 1,T 2 2,?_⟩
    ext i j
    by_cases he : i = j
    · subst j
      rw [diag,diagonal_apply_eq,values]
      by_cases h0 : i = 0
      · simp [h0]
      by_cases h1 : i = 1
      · simp [h1]
      have hc := compare_mass h 2 i
      rw [mass_diag h,mass_diag h] at hc
      have hw : weight 2 = 1 := ite_eq_right (by decide)
      have hw' : weight i = 1 := ite_eq_right (by simp [h0,h1])
      simpa [hw,hw',h0,h1] using hc
    · rw [off h i j he,diag,diagonal_apply_ne _ he]
  · rintro ⟨a,b,c,rfl⟩
    have hm (j : Fin 6) : mass (diag a b c) j = weight j * c := by
      have hh : mass (diag a b c) j = weight j * values a b c j := by
        simp [mass,diag,Matrix.diagonal_apply]
      rw [hh,weight,values]
      split_ifs <;> simp_all
    apply (algebra_iff _).mpr
    intro p i j
    by_cases h : i = j
    · rw [h]
    · rw [entry,entry,hm,hm]
      simp only [diag,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]
      ring

end NcCubic.Paper.HessianExample
