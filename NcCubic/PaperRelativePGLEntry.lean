/- The intrinsic tensor coordinates of a framed point are
the products of the coefficients of F and the coordinates of P.
The matrix Jacobi polynomials evaluate to the same equations. -/
module
public import NcCubic.PaperFamilyGlobal
public import NcCubic.PaperRelativePGLFrames
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open MvPolynomial JacobiEquations Family Family.Incidence
attribute [local instance] coeffFintype
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (x : Representative N A)

def entry : MatrixRing N →+* A :=
  eval₂Hom (algebraMap ℂ A) (fun z =>
    coefficients x.equation.form z.1 * (basis N A).equivFun x.tensor z.2)

theorem entry_X (e : Coeff N) (s : Variables N) :
    entry x (X (e,s)) = coefficients x.equation.form e * (basis N A).equivFun x.tensor s :=
  eval₂Hom_X' _ _ _

theorem entry_C (z : ℂ) : entry x (C z) = algebraMap ℂ A z := eval₂Hom_C _ _ _

theorem entry_base (f : A →ₐ[ℂ] B) :
    f.toRingHom.comp (entry x) = entry (x.base f.toRingHom) := by
  ext z
  · simp only [RingHom.comp_apply,entry_C]
    exact f.commutes _
  · rcases z with ⟨e,s⟩
    rw [RingHom.comp_apply,entry_X,entry_X,map_mul]
    simp only [Representative.base,Equation.base,coefficients,coeff_map,
      tensorBase,LinearEquiv.apply_symm_apply]

theorem entry_scale (u : Aˣ) : entry (x.scale u) = entry x := by
  ext z
  · simp only [RingHom.comp_apply,entry_C]
  · rcases z with ⟨e,s⟩
    rw [entry_X,entry_X]
    simp only [Representative.scale,scale_coeff,map_smul,Pi.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,Units.mul_inv,one_mul]

theorem entry_row (e : Coeff N) (i j k : Fin N) :
    entry x (row e i j k) = coefficients x.equation.form e * ordered x.tensor i j k := by
  have he (s : Variables N) : entry x (C (ordered (basis N ℂ s) i j k)) =
      ordered (basis N A s) i j k := by rw [entry_C,ordered_basis_map]
  simp only [row,map_sum,map_mul,he,entry_X]
  conv_rhs => rw [← (basis N A).sum_repr x.tensor]
  simp only [ordered,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [mul_comm,mul_assoc]; rfl)

theorem entry_bracket (i j : Fin N) :
    map (entry x) (matrixBracket N i j) =
      contraction x.equation.form (ordered x.tensor) i j := by
  conv_rhs => rw [← ofCoeffs_coefficients x.equation.homogeneous]
  rw [matrixBracket,map_sum]
  simp only [contraction,ofCoeffs,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul,map_C,entry_row,map_mul,← pderiv_map,map_monomial,map_one]
  have he : (monomial e.val (coefficients x.equation.form e) : Form N A) =
      C (coefficients x.equation.form e) * monomial e.val 1 := by rw [C_mul_monomial,mul_one]
  rw [he,pderiv_mul,pderiv_C,zero_mul,zero_add]
  ring

theorem entry_equation (t : JacobiEquations.Index N) :
    entry x (matrixEquation t) =
      JacobiEquations.equation x.equation.form (ordered x.tensor) t := by
  simp only [matrixEquation,JacobiEquations.equation,self,← coeff_map,cyclic,map_add,map_sum,
    map_mul,← pderiv_map,entry_bracket]

end NcCubic.Paper.RelativePGL
