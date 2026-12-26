/- Linear substitution for the actual biderivations on the standard
charts. In the alternating cubic expression the two correction terms
coming from the source denominator cancel. -/
module
public import NcCubic.PaperAutAction
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open MvPolynomial Family JacobiEquations
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem weighted_pair {N : ℕ} {R : Type} [CommRing R] (X U a b : Fin N → R)
    (q : Fin N → Fin N → R) :
    (∑ k, (∑ l, (q k l - X k * U l + X l * U k) * b l) * a k) =
      (∑ k, ∑ l, (a k * b l) * q k l) -
        (∑ k, a k * X k) * (∑ l, b l * U l) +
        (∑ k, b k * X k) * (∑ l, a l * U l) := by
  rw [mul_comm (∑ k, b k * X k),Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (F : Equation N A)
  (M : GLN N A) (P Q : Exterior N A)

def correction (i a : Fin N) := ∑ k, C (M.val a k) * F.contract P i k

omit [Algebra ℂ A] in
theorem pulled_pair (a b : Fin N) :
    transform M⁻¹ (bivectorTransform M (F.contract P) a b) =
      ∑ k, ∑ l, C (M.val a k * M.val b l) * F.contract P k l := by
  simp only [bivectorTransform,map_sum,map_mul (transform _),transform_C,← AlgHom.comp_apply,
    ← transform_mul,inv_mul_cancel,transform_one,AlgHom.id_apply]

theorem linear_op (i a b : Fin N) :
    ((F.bivector P).bracket i).op (F.chart i (linearForm M.val a)) (F.chart i (linearForm M.val b)) =
      F.chart i (transform M⁻¹ (bivectorTransform M (F.contract P) a b)) -
        F.chart i (linearForm M.val a) * F.chart i (correction F M P i b) +
        F.chart i (linearForm M.val b) * F.chart i (correction F M P i a) := by
  rw [Biderivation.formula,pulled_pair]
  simp only [pairing,direction,linearForm_deriv,← (F.encodes_bivector P).entry,
    Equation.output,Family.eulerWedge2,map_add,map_sub,map_mul,F.chart_self,one_mul]
  simp only [
    linearForm,correction,map_sum]
  exact weighted_pair (fun k => F.chart i (X k)) (fun k => F.chart i (F.contract P i k))
    (fun k => F.chart i (C (M.val a k))) (fun k => F.chart i (C (M.val b k)))
    (fun k l => F.chart i (F.contract P k l))

theorem alternating_linear_op (h : F.contract Q = bivectorTransform M (F.contract P))
    (i j a b : Fin N) :
    let y := fun k => F.chart i (linearForm M.val k)
    let B := ((F.bivector P).bracket i).op
    y j * B (y a) (y b) - y a * B (y j) (y b) + y b * B (y j) (y a) =
      F.chart i (transform M⁻¹ (F.output Q j a b)) := by
  dsimp only
  rw [linear_op,linear_op,linear_op,Equation.output,Family.eulerWedge2,h]
  simp only [map_add,map_sub,map_mul,transform_X,inv_inv]
  ring

end NcCubic.Paper.SchemeAut
