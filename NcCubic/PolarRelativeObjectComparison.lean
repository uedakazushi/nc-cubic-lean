/- For a discrete pullback groupoid the comparison itself is an
equivalence of the represented stack with the 2-fibre product. -/
module
public import NcCubic.PolarRelativeObjectProduct
public import NcCubic.PolarRelativePreExact

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


namespace Squares
variable {f : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {q : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}
    (s : Squares f p q g) (h : DiscreteArrows Y)

def objectComparison : represented W ⥤ᵇ product (quotientStackMap q) (fromObject g) :=
  (before W).comp (s.strict.compare.comp (toObjectProduct q g h))

theorem object_first :
    (s.objectComparison h).toFunctor ⋙ (first _ _).toFunctor = (fromObject f).toFunctor := rfl

theorem object_second :
    (s.objectComparison h).toFunctor ⋙ (second _ _).toFunctor =
      (before W).toFunctor ⋙ (pre p).toFunctor ⋙ (inverse (before_equiv h)).toFunctor := rfl

theorem object_equiv (hw : DiscreteArrows W)
    (hq : IsPullback q.toGroupoidHom.mapArrows X.source.hom Z.source.hom
      q.toGroupoidHom.mapObjects) :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver (represented W).p
      (product (quotientStackMap q) (fromObject g)).p (s.objectComparison h).toFunctor) :=
  equiv_of_presents (presents_precomp
    (presents_precomp (presents_toObjectProduct q g h) _ (presents W).source
      (s.strict.equiv (presents X).source (presents Y).source (lifts_pre q hq))) _
    (represented_fibred W) (before_equiv hw)) (liftedFibredCategory_isStack W.objects)

end Squares
end NcCubic.Paper.RelativeFibre.Descent
