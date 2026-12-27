/- The scheme of arrows represents the self-intersection of the
canonical projection on every site-small model of the quotient. -/
module
public import NcCubic.StackQuotientCorners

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

def comparison :
    fibredCategory C S hS G.arrows.obj ⟶ (square (projection G e)).pt :=
  Bicategory.InducedBicategory.mkHom {
    toFunctor := (liftedFibredCategoryUp G.arrows).toFunctor ⋙
      arrowToRelativeProduct G ⋙ corners G e
    w := rfl }

theorem comparison_equivalence : (comparison G e).hom.toFunctor.IsEquivalence := by
  have he : (liftedFibredCategoryUp G.arrows).toFunctor.IsEquivalence :=
    (ULiftHom.equiv (C := (fibredCategory C S hS G.arrows.obj).val.obj)).isEquivalence_functor
  have := isEquivalence_arrowToRelativeProduct G
  have := equivalence_corners G e
  change ((liftedFibredCategoryUp G.arrows).toFunctor ⋙
    arrowToRelativeProduct G ⋙ corners G e).IsEquivalence
  infer_instance

theorem self_intersection :
    ∃ α, Nonempty (Bicategory.IsTwoFibreProduct
      (relation G.source.hom G.target.hom (projection G e) α)) :=
  of_comparison _ _ (projection G e) (comparison G e)
    (comparison_equivalence G e) (Iso.refl _) (Iso.refl _)

end NcCubic.Paper.StackQuotient.Charts
