/- Pure tensors in the sheaf tensor product, restrictions, and
compatibility of the coefficients of a global section in local frames. -/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct
variable {X : Scheme.{0}} (A B : X.Modules) {U V : X.Opens}

abbrev tensor : X.Modules := ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj A).obj B

def tmul (s : Γ(A,U)) (t : Γ(B,U)) : Γ(tensor A B,U) :=
  toTensorSheafSection X.toRingedSpace A B (op U) (s ⊗ₜ[Γ(X,U)] t)

abbrev restrict (h : V ≤ U) (s : Γ(A,U)) : Γ(A,V) := A.presheaf.map (homOfLE h).op s

theorem tmul_res (h : V ≤ U) (s : Γ(A,U)) (t : Γ(B,U)) :
    restrict (tensor A B) h (tmul A B s t) =
      tmul A B (restrict A h s) (restrict B h t) :=
  (PresheafOfModules.naturality_apply
    (sheafifyUnit X.toRingedSpace
      (PresheafOfModules.tensorObj (O := X.presheaf) A.val B.val))
    (homOfLE h).op (s ⊗ₜ[Γ(X,U)] t)).symm

theorem tmul_shift (c : Γ(X,U)) (s : Γ(A,U)) (t : Γ(B,U)) :
    tmul A B (c • s) t = tmul A B s (c • t) :=
  congrArg (toTensorSheafSection X.toRingedSpace A B (op U))
    (TensorProduct.smul_tmul c s t)

theorem tmul_zero (t : Γ(B,U)) : tmul A B 0 t = 0 := by
  unfold tmul toTensorSheafSection
  erw [TensorProduct.zero_tmul]
  exact map_zero _

theorem compare_frames (x y : Γ(B,U))
    (hx : Function.Injective (fun s : Γ(A,U) => tmul A B s x))
    (c d : Γ(X,U)) (hxy : c • x = d • y)
    (s t : Γ(A,U)) (h : tmul A B s x = tmul A B t y) : d • s = c • t := by
  apply hx
  change tmul A B (d • s) x = tmul A B (c • t) x
  rw [tmul_shift A B c,hxy,← tmul_shift]
  have hm (u : Γ(A,U)) (v : Γ(B,U)) : tmul A B (d • u) v = d • tmul A B u v := by
    unfold tmul toTensorSheafSection
    erw [← TensorProduct.smul_tmul']
    exact map_smul _ _ _
  rw [hm,hm,h]

end NcCubic.Paper.LowTwist
