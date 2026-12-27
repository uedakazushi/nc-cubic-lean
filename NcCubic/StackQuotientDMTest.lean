/- A surjective étale chart from the represented fibre category
gives Stacks 03YO, including in larger universes via equivalence. -/
module
public import NcCubic.StackQuotientSchemeAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalenceUniverses
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleSite
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}

theorem dm_of_chart (hX : IsAlgebraicStack.{0,0} C S hS X.val)
    {T : BigFppfOver C S hS} (a : fibredCategory C S hS (yoneda.obj T) ⟶ X)
    (h : Stack.IsRepresentableByAlgebraicSpaces C S hS a.hom)
    (hs : RelativeProperty C S hS (Space.surjectiveMorphismProperty C S hS) a)
    (he : RelativeProperty C S hS (Space.etaleMorphisms C S hS) a) :
    IsDeligneMumfordStackUniv.{0,0} C S hS X.val := by
  refine ⟨hX,X.property,T,(fromScheme T a).hom,fromScheme_representable T a h,?_⟩
  intro V p hp F hF hE
  exact ⟨fromScheme_property T a _ hs V p hp F hF hE,
    fromScheme_property T a _ he V p hp F hF hE⟩

end NcCubic.Paper.StackQuotient.Charts
