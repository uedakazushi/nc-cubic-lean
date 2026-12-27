/- The locally closed quotient strata with their actual reduced
algebraic stack structures on both presentations. -/
module
public import NcCubic.StackQuotientAlgebraic
public import NcCubic.PaperRelativePGLReducedLayers
public import StacksFrontier.AlgebraicGeometry.Stacks.FaithfulRepresentableUnconditional

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}

theorem all_substacks (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (i : Index N) (h3 : 3 ≤ N) : ReducedQuotients s u i h3 := by
  apply reduced_quotients s u i h3 (fun H hs => H.has_model hs)
  intro X Y f h
  exact AlgebraicStacks.isRepresentableByAlgebraicSpaces_of_faithful C Base s.pair.base f h

end NcCubic.Paper.RelativePGL.Stratum
