/- Transfer an étale chart between fibre categories with different
universes of objects and arrows, keeping the same big fppf site. -/
module
public import NcCubic.StackQuotientRelativeAtlas
public import NcCubic.StackQuotientDMTest
public import StacksFrontier.AlgebraicGeometry.Stacks.PresentationEtaleSource
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtaleComposition

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}

theorem dm_of_chart_over {Y : BasedCategory.{1,1} (BigFppfOver C S hS)}
    (e : StacksRepresentableCFG.EquivalenceOver Y.p X.val.p)
    (hX : IsAlgebraicStack.{0,0} C S hS X.val)
    {T : BigFppfOver C S hS} (a : fibredCategory C S hS (yoneda.obj T) ⟶ X)
    (hs : RelativeProperty C S hS (Space.surjectiveMorphismProperty C S hS) a)
    (he : RelativeProperty C S hS (Space.etaleMorphisms C S hS) a) :
    IsDeligneMumfordStackUniv.{0,0} C S hS Y := by
  have hr : Stack.IsRepresentableByAlgebraicSpaces C S hS a.hom :=
    isRepresentableByAlgebraicSpaces_of_isAlgebraicStack C S hS hX
      (isRepresentableByAlgebraicSpace_fibredCategory C S hS _ (space T).property) a
  exact isDeligneMumfordStackUniv_of_equivalenceOver C S hS
    (𝒳 := X.val) (𝒴 := Y) e.symm (dm_of_chart (X := X) hX a hr hs he)

end NcCubic.Paper.StackQuotient.Charts
