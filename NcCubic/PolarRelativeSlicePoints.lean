/- On scheme points, the chart through the atlas is exactly
the corresponding map of schemes followed by the quotient. -/
module
public import NcCubic.PolarRelativeChartPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false


open StackQuotient
namespace Descent
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {W X : GroupoidScheme S}
    (hW : Suitable C W) (hX : Suitable C X) (i : W.Hom X)
    (a : Model (quotientStack hX.realization))

abbrev slicePoints :=
  Stack.points C S hW.base _ (schemeFibredCategory C S hW.base hW.objectSite).property

def sliceEquiv : slicePoints hW ≃ W.objects.left :=
  (chartPoints (W := hW.realization) (schemeFibredCategory C S hW.base hW.objectSite)
    (elems hW).toBasedEquivalence).trans hW.objEquiv

theorem throughAtlas_value (z : slicePoints hW) :
    Stack.pointsMap C S hW.base _ (schemeFibredCategory C S hW.base hW.objectSite).property
        a.src (throughAtlas hW hX i a).hom z =
      a.pointEquiv.symm (hX.atlas (i.mapObjects.left (sliceEquiv hW z))) := by
  let p := chartPoints (W := hW.realization) (schemeFibredCategory C S hW.base hW.objectSite)
    (elems hW).toBasedEquivalence z
  refine (chart_value (schemeFibredCategory C S hW.base hW.objectSite)
    (elems hW).toBasedEquivalence (realize hW hX i) a z).trans ?_
  apply congrArg a.pointEquiv.symm
  apply congrArg hX.onPoints
  apply hX.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Space.pointsToScheme_pointsMap_yoneda C S hW.base
    (schemeSiteMap C hW.base hW.objects hX.objects i.mapObjects) p

end Descent
end NcCubic.Paper.RelativeFibre
