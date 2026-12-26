/- Linear substitutions over a general base, with the contravariant
convention F ↦ F ∘ g⁻¹. -/
module
public import NcCubic.PaperJacobiParameters
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial

abbrev Form (N : ℕ) (A : Type*) [CommRing A] := MvPolynomial (Fin N) A
abbrev GLN (N : ℕ) (A : Type*) [CommRing A] := Matrix.GeneralLinearGroup (Fin N) A
abbrev PGLN (N : ℕ) (A : Type*) [CommRing A] := Matrix.ProjGenLinGroup (Fin N) A
abbrev scalar (N : ℕ) {A : Type*} [CommRing A] := Matrix.GeneralLinearGroup.scalar (Fin N) (R := A)

variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def linearForm (M : Matrix (Fin N) (Fin N) A) (i : Fin N) : Form N A :=
  ∑ j, C (M i j) * X j

theorem linearForm_degree (M : Matrix (Fin N) (Fin N) A) (i : Fin N) :
    (linearForm M i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

def transform (g : GLN N A) : Form N A →ₐ[A] Form N A := aeval (linearForm (g⁻¹).val)

theorem transform_homogeneous {F : Form N A} {d : ℕ} (h : F.IsHomogeneous d) (g : GLN N A) :
    (transform g F).IsHomogeneous d := by
  simpa only [transform,one_mul] using h.aeval _ (linearForm_degree (g⁻¹).val)

@[simp] theorem transform_X (g : GLN N A) (i : Fin N) :
    transform g (X i) = linearForm (g⁻¹).val i := aeval_X _ _

@[simp] theorem transform_C (g : GLN N A) (a : A) : transform g (C a) = C a := aeval_C _ _

theorem transform_one : transform (1 : GLN N A) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linearForm,Matrix.one_apply,ite_mul]

theorem transform_mul (g h : GLN N A) :
    transform (g*h) = (transform g).comp (transform h) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,transform_X,transform_X,mul_inv_rev,Units.val_mul]
  simp only [linearForm,Matrix.mul_apply,map_sum,map_mul,transform_C,transform_X,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem transform_base (f : A →+* B) (g : GLN N A) (F : Form N A) :
    transform (Matrix.GeneralLinearGroup.map f g) (map f F) = map f (transform g F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,hF,map_X,transform_X,map_mul,map_mul,transform_X,← map_inv]
    simp only [linearForm,map_sum,map_mul,map_C,map_X]
    rfl

theorem chain (x : Fin N → Form N A) (F : Form N A) (j : Fin N) :
    pderiv j (aeval x F) = ∑ i, aeval x (pderiv i F) * pderiv j (x i) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg,add_mul,Finset.sum_add_distrib]
  | mul_X f a hf =>
    simp only [map_mul,aeval_X,pderiv_mul,hf,map_add,
      Finset.sum_add_distrib,add_mul,Finset.sum_mul]
    simp only [pderiv_X,Pi.single_apply,apply_ite,map_one,map_zero,
      mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem linearForm_deriv (M : Matrix (Fin N) (Fin N) A) (i j : Fin N) :
    pderiv j (linearForm M i) = C (M i j) := by
  simp [linearForm,pderiv_X,Pi.single_apply]

theorem transform_deriv (g : GLN N A) (F : Form N A) (j : Fin N) :
    pderiv j (transform g F) = ∑ i, transform g (pderiv i F) * C ((g⁻¹).val i j) := by
  rw [transform,chain]
  simp only [linearForm_deriv]

theorem transform_gradient (g : GLN N A) (F : Form N A) (i : Fin N) :
    ∑ j, C (g.val j i) * pderiv j (transform g F) = transform g (pderiv i F) := by
  simp only [transform_deriv,Finset.mul_sum]
  rw [Finset.sum_comm]
  have aux (k : Fin N) :
      ∑ j, C (g.val j i) * (transform g (pderiv k F) * C ((g⁻¹).val k j)) =
        transform g (pderiv k F) * C ((1 : Matrix (Fin N) (Fin N) A) k i) := by
    rw [← Units.inv_mul g,Matrix.mul_apply,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [map_mul]; ring)
  simp only [aux]
  simp [Matrix.one_apply]

end NcCubic.Paper.Family
