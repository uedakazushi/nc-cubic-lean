/- A single global quadratic ideal in the affine tensor coordinates.
Its restriction to each projective standard open is the full universal
Jacobi ideal, with no radical. -/
module
public import NcCubic.PaperFamilyIncidence
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations
attribute [local instance] coeffFintype
variable {N : ℕ}

def row (e : Coeff N) : Array3 N (MatrixRing N) :=
  fun i j k => ∑ s, C (ordered (basis N ℂ s) i j k) * X (e,s)

def matrixBracket (N : ℕ) : Pair N (MatrixRing N) :=
  fun i j => ∑ e : Coeff N, contraction (monomial e.val 1) (row e) i j

def matrixEquation (t : JacobiEquations.Index N) : MatrixRing N :=
  let r := matrixBracket N
  let c := cyclic r r t.1.1 t.1.2.1 t.1.2.2
  (c+c).coeff t.2

def jacobiIdeal (N : ℕ) : Ideal (MatrixRing N) :=
  Ideal.span (Set.range matrixEquation)

variable (d : Coeff N)

theorem matrixEval_row (e : Coeff N) (i j k : Fin N) :
    matrixEval d (row e i j k) =
      C (chartCoordinates d e) * universal N (BaseRing d) i j k := by
  simp only [row,universal,map_sum,map_mul,matrixEval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have he : matrixEval d (C (ordered (basis N ℂ s) i j k)) =
      C (ordered (basis N (BaseRing d) s) i j k) := by
    rw [matrixEval,eval₂Hom_C,RingHom.comp_apply,ordered_basis_map]
  rw [he]
  ring

theorem matrixEval_bracket (i j : Fin N) :
    map (matrixEval d) (matrixBracket N i j) =
      contraction (map C (chartForm d)) (universal N (BaseRing d)) i j := by
  rw [matrixBracket,map_sum,chartForm,map_ofCoeffs]
  simp only [contraction,ofCoeffs,Function.comp_apply,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul,map_C,matrixEval_row,map_mul,← pderiv_map,map_monomial,map_one]
  have he : (monomial e.val (C (chartCoordinates d e)) : Form N (LocalRing d)) =
      C (C (chartCoordinates d e)) * monomial e.val 1 := by rw [C_mul_monomial,mul_one]
  rw [he,pderiv_mul,pderiv_C,zero_mul,zero_add]
  ring

theorem matrixEval_equation (t : JacobiEquations.Index N) :
    matrixEval d (matrixEquation t) =
      JacobiEquations.equation (map C (chartForm d)) (universal N (BaseRing d)) t := by
  simp only [matrixEquation,JacobiEquations.equation,self,← coeff_map,cyclic,map_add,map_sum,map_mul,
    ← pderiv_map,matrixEval_bracket]

theorem matrixEval_ideal :
    (jacobiIdeal N).map (matrixEval d) = universalIdeal (chartForm d) := by
  rw [jacobiIdeal,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f : JacobiEquations.Index N → LocalRing d => Ideal.span (Set.range f))
    (funext (matrixEval_equation d))

end NcCubic.Paper.Family.Incidence
