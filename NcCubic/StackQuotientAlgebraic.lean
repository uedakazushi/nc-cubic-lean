/- The stacks of the presentations on their actual sites admit
algebraic models. Apply Stacks 04TK with its bootstrap discharged. -/
module
public import NcCubic.StackQuotientFiniteModel
public import NcCubic.StackQuotientSmooth
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.SmoothQuotientStackModel

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Suitable
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (H : Suitable C G)

theorem algebraic (hs : Smooth G.source.left) : H.Algebraic :=
  isAlgebraicStack_quotientStack_of_isSmooth_unconditional.{0,0} (H.smooth hs)

theorem has_model (hs : Smooth G.source.left) : H.HasModel :=
  exists_algebraicStacks_equivalenceOver_quotientStack.{0,0} (H.smooth hs)

end NcCubic.Paper.StackQuotient.Suitable
