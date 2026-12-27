/- On classes of field-valued points the stack map induced by a
groupoid morphism commutes with the two atlas maps. -/
module
public import NcCubic.PolarRelativeRealize
public import NcCubic.StackQuotientPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.Functoriality

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open StackQuotient StackQuotient.FieldChart
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS} {X Y : GroupoidInAlgebraicSpaces C S hS B}

theorem descend_map (φ : GroupoidInAlgebraicSpaces.Hom X Y) (x : atlasPoints X) :
    Stack.pointsMap C S hS _ (isFiberedInGroupoids_quotientStack X)
      (isFiberedInGroupoids_quotientStack Y) (quotientStackMap φ) (descend X x) =
      descend Y (Space.pointsMap C S hS _ φ.toGroupoidHom.mapObjects x) := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep x
  let q := Space.FieldValuedPoint.map C S hS _ φ.toGroupoidHom.mapObjects p
  let r := fieldValuedPointMap C S hS _ (quotientStackMap φ) (present X p)
  exact (class_eq_class_iff_hasCommonExtension C S hS _ _ r (present Y q)).mpr
    ⟨r,⟨𝟙 _⟩,⟨(quotientStackMap_commutes φ).inv.toNatTrans.app (view X p)⟩⟩

variable {G H : GroupoidScheme S}
abbrev mapPoints (hG : Suitable C G) (hH : Suitable C H) (f : G.Hom H) :
    hG.points → hH.points :=
  Stack.pointsMap C S hG.base _ hG.fibred hH.fibred (quotientStackMap (realize hG hH f))

theorem map_atlas (hG : Suitable C G) (hH : Suitable C H) (f : G.Hom H)
    (x : G.objects.left) :
    mapPoints hG hH f (hG.atlas x) = hH.atlas (f.mapObjects.left x) := by
  let z := hG.objEquiv.symm x
  refine (descend_map (realize hG hH f) z).trans (congrArg hH.onPoints ?_)
  apply hH.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine (Space.pointsToScheme_pointsMap_yoneda C S hG.base
    (schemeSiteMap C hG.base hG.objects hH.objects f.mapObjects) z).trans ?_
  exact congrArg f.mapObjects.left (hG.objEquiv.apply_symm_apply x)

end NcCubic.Paper.RelativeFibre
