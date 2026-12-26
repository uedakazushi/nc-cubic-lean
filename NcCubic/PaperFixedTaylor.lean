/- First-order expansion of a polynomial along an arbitrary
square-zero ideal. -/
module
public import NcCubic.PaperFamilyDirectional
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

def SquareZero : Prop := ∀ a b, f a = 0 → f b = 0 → a * b = 0

theorem square_polynomial (hf : SquareZero f) {p q : Form N A}
    (hp : map f p = 0) (hq : map f q = 0) : p*q = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_mul]
  change _ = 0
  apply Finset.sum_eq_zero
  intro t _
  apply hf
  · rw [← coeff_map,hp]; rfl
  · rw [← coeff_map,hq]; rfl

def firstOrder (v : Fin N → Form N A) := direction (RingHom.id (Form N A)) v

theorem firstOrder_mul (v : Fin N → Form N A) (p q : Form N A) :
    firstOrder v (p*q) = p * firstOrder v q + q * firstOrder v p :=
  direction_mul _ _ p q

theorem firstOrder_zero (v : Fin N → Form N A) (hv : ∀ i, map f (v i) = 0)
    (p : Form N A) : map f (firstOrder v p) = 0 := by
  simp [firstOrder,direction,map_sum,hv]

theorem taylor (hf : SquareZero f) (v : Fin N → Form N A)
    (hv : ∀ i, map f (v i) = 0) (p : Form N A) :
    aeval (fun i => X i + v i) p = p + firstOrder v p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,firstOrder,direction_C,add_zero]; rfl
  | add p q hp hq =>
    rw [map_add,hp,hq,firstOrder,direction_add]
    ring
  | mul_X p i hp =>
    have hz := square_polynomial f hf (firstOrder_zero f v hv p) (hv i)
    have hx : firstOrder v (X i) = v i := direction_X _ _ i
    rw [map_mul,aeval_X,hp,firstOrder_mul,hx,add_mul,mul_add,mul_add,hz]
    ring

theorem linear_identity (i : Fin N) : linearForm (1 : Matrix _ _ A) i = X i := by
  simpa only [transform_X,inv_one,Units.val_one,AlgHom.id_apply] using
    DFunLike.congr_fun (transform_one (A := A)) (X i)

theorem linear_sub (M L : Matrix (Fin N) (Fin N) A) (i : Fin N) :
    linearForm (M-L) i = linearForm M i - linearForm L i := by
  simp only [linearForm,Matrix.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem linear_smul (c : A) (M : Matrix (Fin N) (Fin N) A) (i : Fin N) :
    linearForm (c • M) i = C c * linearForm M i := by
  simp only [linearForm,Matrix.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

theorem linear_base (M : Matrix (Fin N) (Fin N) A) (i : Fin N) :
    map f (linearForm M i) = linearForm (M.map f) i := by
  simp only [linearForm,map_sum,map_mul,map_C,map_X,Matrix.map_apply]

end NcCubic.Paper.ProjectiveAut
