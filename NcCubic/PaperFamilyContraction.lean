/- Equivariance of the contraction with the homogeneous gradient. -/
module
public import NcCubic.PaperFamilyTensor
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial

variable {N : ℕ} {A : Type*} [CommRing A]

abbrev Pair (N : ℕ) (A : Type*) [CommRing A] := Fin N → Fin N → Form N A

def bivectorTransform (g : GLN N A) (q : Pair N A) (i j : Fin N) : Form N A :=
  ∑ a, ∑ b, C (g.val i a * g.val j b) * transform g (q a b)

theorem contraction_transform (g : GLN N A) (F : Form N A) (P : Exterior N A) :
    contraction (transform g F) (ordered (tensorTransform g P)) =
      bivectorTransform g (contraction F (ordered P)) := by
  funext i j
  simp only [bivectorTransform,contraction,ordered_transform,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_mul (transform g),transform_C,← transform_gradient,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_mul]
  ring

theorem contraction_scale (r : Aˣ) (F : Form N A) (P : Exterior N A) :
    contraction (C (r : A) * F) (ordered ((↑r⁻¹ : A) • P)) =
      contraction F (ordered P) := by
  rw [ordered_smul]
  exact contraction_rescale F (ordered P) r

theorem contraction_base {B : Type*} [CommRing B] (f : A →+* B) (F : Form N A) (P : Exterior N A)
    (i j : Fin N) :
    contraction (map f F) (ordered (tensorBase f P)) i j = map f (contraction F (ordered P) i j) := by
  rw [ordered_base]
  exact contraction_map _ _ _ _ _

end NcCubic.Paper.Family
