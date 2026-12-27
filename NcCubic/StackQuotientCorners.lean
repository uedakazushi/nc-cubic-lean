/- Change all three vertices of the self-intersection of the atlas.
We take the functor from the larger categories to the smaller ones,
so the two projections agree strictly after cancelling the lifts. -/
module
public import NcCubic.StackQuotientCone
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.TwoFibreProduct
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverMapCorners
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open StacksRepresentableCFG TwoFibreProductOver
variable {B : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS B)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (e : StacksRepresentableCFG.EquivalenceOver (quotientStack G).p X.val.p)

def lower (U : AlgebraicSpaces C S hS) :
    StacksRepresentableCFG.EquivalenceOver (liftedFibredCategory U).p
      (fibredCategory C S hS U.obj).val.p :=
  equivalenceOverOfIsEquivalence
    (isFiberedInGroupoids_uliftHom _ (fibredCategory C S hS U.obj).property)
    (fibredCategory C S hS U.obj).property (liftedFibredCategoryDown U).toFunctor rfl
    (ULiftHom.equiv (C := (fibredCategory C S hS U.obj).val.obj)).isEquivalence_inverse

def projection : fibredCategory C S hS G.objects.obj ⟶ X :=
  Bicategory.InducedBicategory.mkHom ((quotientStackProjection G).comp
    ⟨e.hom.functor,e.hom.w⟩)

def cell :
    (liftedQuotientStackProjection G).toFunctor ⋙ e.hom.functor ≅
      (lower G.objects).hom.functor ⋙ (projection G e).hom.toFunctor :=
  Iso.refl _

theorem vertical (x : (liftedFibredCategory G.objects).obj) :
    X.val.p.IsHomLift (𝟙 (X.val.p.obj (e.hom.functor.obj ((liftedQuotientStackProjection G).obj x))))
      ((cell G e).hom.app x) := CategoryTheory.IsHomLift.id rfl

def corners :=
  mapCorners (lower G.objects).hom.w (lower G.objects).hom.w e.hom.w
    (cell G e) (cell G e) (vertical G e) (vertical G e)

theorem equivalence_corners : (corners G e).IsEquivalence :=
  isEquivalence_mapCorners (lower G.objects) (lower G.objects) e
    (projection G e).hom.w (projection G e).hom.w
    (cell G e) (cell G e) (vertical G e) (vertical G e)

end NcCubic.Paper.StackQuotient.Charts
