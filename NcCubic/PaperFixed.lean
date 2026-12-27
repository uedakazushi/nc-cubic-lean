/- A-v66, Proposition pg-fixed-stack-algebraic. -/
module
public import NcCubic.StackQuotientAlgebraic
public import NcCubic.PaperStackModels

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem fixed : FixedStatement := by
  apply fixed_of_models
  intro n hn F C H
  have := ProjectiveAut.etale_source F (Nat.succ_pos (n+1))
  exact H.has_model inferInstance

end NcCubic.Paper
