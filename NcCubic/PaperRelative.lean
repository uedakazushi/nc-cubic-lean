/- A-v66, Theorem pg-relative-stack-algebraic. -/
module
public import NcCubic.PaperFixed
public import NcCubic.PaperRelativeModels
public import NcCubic.PaperAutStackMaps

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem relative : RelativeStatement := by
  apply relative_of_models fixed (fun H hs => H.has_model hs)
  intro n hn C s hp hc h
  exact AutStack.Projective.representable_of_models s hp hc h

end NcCubic.Paper
