/- 2-pullback along a specified object of the quotient. The map
from the represented stack first sends the specified section to
the object space, and then takes the atlas map. -/
module
public import NcCubic.PolarRelativeInverse
public import NcCubic.PolarRelativeRepresented
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityProjectionCell

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


abbrev fromObject (g : GroupoidInAlgebraicSpaces.Hom Y Z) : represented Y ⥤ᵇ quotientStack Z :=
  (before Y).comp ((pre g).comp (eta Z))

theorem fromObject_eq (g : GroupoidInAlgebraicSpaces.Hom Y Z) :
    (fromObject g).toFunctor = (liftedFibredCategoryDown Y.objects).toFunctor ⋙
      (objectSpaceMap g).toFunctor ⋙ (quotientStackProjection Z).toFunctor :=
  congrArg (fun F => (liftedFibredCategoryDown Y.objects).toFunctor ⋙ F)
    (pointwiseObjectInclusion_comp_quotientPointwiseMap_comp g)

variable (q : GroupoidInAlgebraicSpaces.Hom X Z) (g : GroupoidInAlgebraicSpaces.Hom Y Z)
    (h : DiscreteArrows Y)

def toObjectProduct :
    product (pre q) (pre g) ⥤ᵇ product (quotientStackMap q) (fromObject g) :=
  change (i := eta X) (j := eta Z) (k := inverse (before_equiv h))
    (f := pre q) (g := pre g) (f' := quotientStackMap q) (g' := fromObject g)
    (triangle q) (triangle_vertical q) (inverse_cell (before_equiv h) ((pre g).comp (eta Z)))
    (inverse_vertical (before_equiv h) ((pre g).comp (eta Z)))

theorem presents_toObjectProduct :
    Presents (BigFppfOver.topology C S hS) (toObjectProduct q g h) :=
  presents_product (f := pre q) (g := pre g) (f' := quotientStackMap q) (g' := fromObject g)
    (i := eta X) (j := eta Z) (k := inverse (before_equiv h))
    (triangle q) (triangle_vertical q) (inverse_cell (before_equiv h) ((pre g).comp (eta Z)))
    (inverse_vertical (before_equiv h) ((pre g).comp (eta Z)))
    (presents X) (presents Z)
    (presents_of_equiv (presents Y).source (represented_fibred Y)
      (liftedFibredCategory_isStack Y.objects) (inverse_equiv (before_equiv h)))

end NcCubic.Paper.RelativeFibre.Descent
