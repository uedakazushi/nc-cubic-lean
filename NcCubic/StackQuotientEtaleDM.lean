/- An étale source map makes the full atlas a surjective étale
chart on any given algebraic model of the fppf quotient. -/
module
public import NcCubic.StackQuotientChartTransfer

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open Stacks.Groupoids
variable {G : GroupoidScheme S} (H : Suitable C G)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S H.base)}
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.p)

theorem atlas_etale (hs : Etale G.source.left) :
    RelativeProperty C S H.base (Space.etaleMorphisms C S H.base) (atlas H e) :=
  atlas_property H e (Space.etaleMorphisms C S H.base)
    ((Space.isEtale_yoneda_map_iff C S H.base (Slice.source H)).mpr hs)

include e in
theorem dm_of_etale (hX : IsAlgebraicStack.{0,0} C S H.base X.val)
    (hs : Etale G.source.left) : H.DM :=
  dm_of_chart_over (X := X) (Y := H.quotient) e hX (T := H.objectSite)
    (atlas H e) (atlas_surjective H e) (atlas_etale H e hs)

end NcCubic.Paper.StackQuotient.Charts
