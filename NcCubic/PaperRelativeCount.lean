/- A-v66, Theorem pg-fermat-relative-count (3), including
the two descriptions of the reduced strata. -/
module
public import NcCubic.StackQuotientSliceExistence
public import NcCubic.PaperRelativeCountStatement

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient RelativePGL
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem relativeCount : RelativeCountStatement := by
  apply relativeCount_of_covers
  intro n hn C s
  let hN := Nat.succ_pos (n+1)
  exact Slice.exists_cover s.pair (source_smooth hN (projectivePairAction hN)) (pair_absolute hN)

end NcCubic.Paper
