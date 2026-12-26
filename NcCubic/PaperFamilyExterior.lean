/- Exterior-cube coordinate transformations over any commutative ring. -/
module
public import NcCubic.PaperFamilyVariables
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations Geometry.KoszulCoordinates
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def tensorTransform (g : GLN N A) : Exterior N A →ₗ[A] Exterior N A :=
  exteriorPower.map 3 g.val.mulVecLin

theorem tensorTransform_one :
    tensorTransform (1 : GLN N A) = LinearMap.id := by
  rw [tensorTransform,Units.val_one,Matrix.mulVecLin_one,exteriorPower.map_id]

theorem tensorTransform_mul (g h : GLN N A) :
    tensorTransform (g*h) = (tensorTransform g).comp (tensorTransform h) := by
  rw [tensorTransform,Units.val_mul,Matrix.mulVecLin_mul,exteriorPower.map_comp]
  rfl

theorem triple_sum (g : GLN N A) (i j k : Fin N) (x y z : Fin N → A) :
    ∑ a, ∑ b, ∑ c, (g.val i a * g.val j b * g.val k c) * (x a * y b * z c) =
      g.val.mulVecLin x i * g.val.mulVecLin y j * g.val.mulVecLin z k := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  rw [mul_assoc,Finset.sum_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => ?_)))
  ring

theorem transform_volume (g : GLN N A) (i j k : Fin N) (v : Fin 3 → Fin N → A) :
    ordered (tensorTransform g (exteriorPower.ιMulti A 3 v)) i j k =
      ∑ a, ∑ b, ∑ c, (g.val i a * g.val j b * g.val k c) *
        ordered (exteriorPower.ιMulti A 3 v) a b c := by
  have he (v : Fin 3 → Fin N → A) (i j k : Fin N) :
      ordered (exteriorPower.ιMulti A 3 v) i j k =
        (Matrix.of (fun r s : Fin 3 => v s (![i,j,k] r))).det := by
    rw [ordered,coefficient_ιMulti,← Matrix.det_transpose]
    rfl
  rw [tensorTransform,exteriorPower.map_apply_ιMulti]
  have h₂ (i j k : Fin N) : ![i,j,k] 2 = k := rfl
  simp only [he,Matrix.det_fin_three,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,h₂,Function.comp_apply,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,triple_sum]

theorem ordered_transform (g : GLN N A) (P : Exterior N A) (i j k : Fin N) :
    ordered (tensorTransform g P) i j k =
      ∑ a, ∑ b, ∑ c, (g.val i a * g.val j b * g.val k c) * ordered P a b c := by
  have hp : P ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 3
      (M := Fin N → A))) := by rw [exteriorPower.ιMulti_span]; trivial
  induction hp using Submodule.span_induction with
  | mem P h =>
    obtain ⟨v,rfl⟩ := h
    exact transform_volume g i j k v
  | zero => simp [ordered]
  | add P Q _ _ hP hQ =>
    simp only [ordered,map_add,mul_add,Finset.sum_add_distrib] at hP hQ ⊢
    exact congrArg₂ (· + ·) hP hQ
  | smul r P _ hP =>
    simp only [ordered,map_smul,smul_eq_mul] at hP ⊢
    rw [hP]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    rw [mul_left_comm]

end NcCubic.Paper.Family
