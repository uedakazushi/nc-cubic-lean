/- Finite type for the PGL quotient stacks of cubics and Poisson pairs. -/
module
public import NcCubic.PaperAutStackChart
public import NcCubic.PaperRelativePGLStackPoints

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack.Projective
open SchemeOrbit RelativePGL

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN)

theorem finiteType_cubic (X : AlgebraicStacks.{0,0} C Base s.cubic.base)
    (e : StacksRepresentableCFG.EquivalenceOver s.cubic.quotient.p X.val.val.p) :
    AlgebraicStacks.IsFiniteType C Base s.cubic.base (structureMorphism C Base s.cubic.base X) :=
  finiteType_of_quotient s.cubic X e (source_smooth hN (projectiveAction hN)) (cubics_finite hN)

theorem finiteType_pair (X : AlgebraicStacks.{0,0} C Base s.pair.base)
    (e : StacksRepresentableCFG.EquivalenceOver s.pair.quotient.p X.val.val.p) :
    AlgebraicStacks.IsFiniteType C Base s.pair.base (structureMorphism C Base s.pair.base X) :=
  finiteType_of_quotient s.pair X e (source_smooth hN (projectivePairAction hN)) (pairs_finite hN)

end NcCubic.Paper.AutStack.Projective
