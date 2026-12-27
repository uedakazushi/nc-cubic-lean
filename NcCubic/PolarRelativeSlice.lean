/- The model of a represented stack given by the literal slice of
the site. The induced map of two such models is postcomposition by
the original scheme map. -/
module
public import NcCubic.PolarRelativeVia

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open StackQuotient.Charts (fromScheme)
namespace Descent
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {W X : GroupoidScheme S}
    (hW : Suitable C W) (hX : Suitable C X)

def elems : StacksRepresentableCFG.EquivalenceOver
    (schemeFibredCategory C S hW.base hW.objectSite).val.p
    (schemeModel hW.realization).small.p :=
  PresheafOfCategories.sliceElementsEquivalenceOver hW.objectSite

abbrev sliceModel : Model (represented hW.realization) :=
  (schemeModel hW.realization).replace (U := schemeFibredCategory C S hW.base hW.objectSite)
    (elems hW)

variable (i : W.Hom X)

def throughAtlas (a : Model (quotientStack hX.realization)) :
    schemeFibredCategory C S hW.base hW.objectSite ⟶ a.cfg :=
  fromScheme hW.objectSite (X := a.cfg)
    (onObjects (realize hW hX i) ≫ atlas hX.realization a)

theorem slice_leg (a : Model (quotientStack hX.realization)) :
    (sliceModel hW).mor a (fromObject (realize hW hX i)) = throughAtlas hW hX i a := by
  unfold sliceModel
  rw [Model.replace_mor,atlas_leg]
  rfl

theorem site_map {hS : C.Contains S} {B : AlgebraicSpaces C S hS}
    {U V : GroupoidInAlgebraicSpaces C S hS B} (f : GroupoidInAlgebraicSpaces.Hom U V) :
    (schemeModel U).mor (schemeModel V) (liftedAssociatedMap f.objectsMap) = onObjects f := rfl

theorem slice_map :
    (sliceModel hW).mor (sliceModel hX) (liftedAssociatedMap (realize hW hX i).objectsMap) =
      schemeFibredCategoryMap C S hW.base
        (schemeSiteMap C hW.base hW.objects hX.objects i.mapObjects) := by
  unfold sliceModel
  rw [Model.replace_both,site_map]
  exact postcompose_slice (schemeSiteMap C hW.base hW.objects hX.objects i.mapObjects)

end Descent
end NcCubic.Paper.RelativeFibre
