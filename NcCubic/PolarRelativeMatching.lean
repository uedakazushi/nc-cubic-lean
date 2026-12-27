/- An object-space isomorphism over the target identifies the
local images used in the description of the residual gerbe. -/
module
public import NcCubic.PolarRelativeGenerated

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


variable (f : GroupoidInAlgebraicSpaces.Hom X Z)
    (g : GroupoidInAlgebraicSpaces.Hom Y Z)

theorem iso_criterion
    (hf : (quotientStackMap f).toFunctor.Full)
    (hk : (quotientStackMap f).toFunctor.Faithful)
    (e : X.objects.obj ≅ Y.objects.obj)
    (he : e.hom ≫ g.toGroupoidHom.mapObjects = f.toGroupoidHom.mapObjects)
    (z : (quotientStack Z).obj) :
    Image (quotientStackMap f) ((quotientStack Z).p.obj z) z ↔
      LocalImage (BigFppfOver.topology C S hS) (fromObject g) ((quotientStack Z).p.obj z) z := by
  refine image_criterion f g hf hk ?_ ?_ z
  · intro x
    let y : (represented Y).obj :=
      ULiftHom.objUp.{1,1} ⟨site x,Discrete.mk (e.hom.app (op (site x)) (sectionAt x))⟩
    exact ⟨y,congrArg (mk Z (site x))
      (ConcreteCategory.congr_hom (NatTrans.congr_app he.symm (op (site x))) (sectionAt x))⟩
  · intro y
    let x := (before Y).obj y
    have hi : e.inv ≫ f.toGroupoidHom.mapObjects = g.toGroupoidHom.mapObjects := by
      rw [← he,Iso.inv_hom_id_assoc]
    exact ⟨mk X (site x) (e.inv.app _ (sectionAt x)),rfl,
      congrArg (mk Z (site x)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app hi (op (site x))) (sectionAt x))⟩

end NcCubic.Paper.RelativeFibre.Descent
