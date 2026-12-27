/- The quotient of the given groupoid is Deligne–Mumford if it
admits an algebraic model and a covering étale slice. -/
module
public import NcCubic.StackQuotientSlicedChart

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

include e in
theorem dm_of_cover (u : Slice.Cover H)
    (hX : IsAlgebraicStack.{0,0} C S H.base X.val) : H.DM :=
  dm_of_sliced_chart (X := X) (Y := H.quotient) (Slice.source H) (Slice.target H)
    (atlas H e) e hX (local_lifts H.realization e) (self_intersection H.realization e)
    u.cartesian u.etale u.surjective

end NcCubic.Paper.StackQuotient.Charts
