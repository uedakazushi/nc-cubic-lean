/- The projective hypersurface over Spec A as a model of the base
change. Comparison with the canonical restriction of automorphisms. -/
module
public import NcCubic.PaperAutModelDetect
public import NcCubic.PaperAutGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme
open SchemeOrbit (Base)
open Constant (source aut proj transition)
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ)
  (A : Type) [CommRing A] [Algebra ℂ A]

def scalarModel : Model (over F) (affine A) where
  total := Over.mk (projection (source F A) ≫ Constant.toComplex A)
  image := Over.homMk (proj F A) (Constant.square F A).w
  param := Over.homMk (projection (source F A)) rfl
  cart := Constant.square F A

variable {A} {B : Type} [CommRing B] [Algebra ℂ B] {W : Over Base}

theorem scalarModel_join (e : A →ₐ[ℂ] B) (x : W ⟶ over F) (v : W ⟶ affine B) :
    ((scalarModel F A).join x (v ≫ affineMap e)).left =
      ((scalarModel F B).join x v).left ≫ transition F e := by
  have h := congrArg Over.Hom.left ((scalarModel F A).join_image x (v ≫ affineMap e))
  have k := congrArg Over.Hom.left ((scalarModel F B).join_image x v)
  have hu := congrArg Over.Hom.left ((scalarModel F A).join_param x (v ≫ affineMap e))
  have hv := congrArg Over.Hom.left ((scalarModel F B).join_param x v)
  apply (Constant.square F A).hom_ext
  · rw [Category.assoc,Constant.transition_proj]
    exact h.trans k.symm
  · rw [Category.assoc,transport_projection,← Category.assoc]
    exact hu.trans (congrArg (· ≫ (affineMap e).left) hv.symm)

theorem scalarModel_restrict (e : A →ₐ[ℂ] B) (φ : aut F A) :
    (scalarModel F A).restrict (scalarModel F B) (affineMap e) φ = Constant.extend F e φ := by
  apply (scalarModel F B).ext
  intro V x t
  rw [Model.atPoint_restrict]
  apply Over.OverMorphism.ext
  change ((scalarModel F A).join x (t ≫ affineMap e)).left ≫
    arrow (source F A) φ ≫ proj F A = ((scalarModel F B).join x t).left ≫
    arrow (source F B) (Constant.extend F e φ) ≫ proj F B
  rw [scalarModel_join,Category.assoc,← change_transport_assoc,Constant.transition_proj]

theorem scalarModel_eval (e : A →ₐ[ℂ] B) (φ : aut F A) (x : W ⟶ over F) (t : W ⟶ affine B) :
    (scalarModel F B).atPoint (Constant.extend F e φ) x t =
      (scalarModel F A).atPoint φ x (t ≫ affineMap e) :=
  (congrArg (fun u => (scalarModel F B).atPoint u x t)
    (scalarModel_restrict F e φ).symm).trans
      ((scalarModel F A).atPoint_restrict _ _ _ _ _)

end NcCubic.Paper.SchemeAut
