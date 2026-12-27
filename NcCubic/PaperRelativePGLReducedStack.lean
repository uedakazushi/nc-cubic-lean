/- A simultaneous fppf site and equivalence of the two quotient stacks
of an exact-rank locus, respecting the full embeddings in the ambient
stacks. The sites are inherited from the ambient presentations. -/
module
public import NcCubic.PaperRelativePGLReducedRank
public import NcCubic.PaperRelativePGLReducedPoints
public import NcCubic.PaperRelativePGLStackPoints
public import NcCubic.PaperRelativePGLLocalObjects

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN) (u : Suitable C (pairPresentation hN))
  (i : Index N) (h3 : 3 ≤ N)

abbrev projectiveSite : Suitable C (pglAction hN i h3).groupoid :=
  restricted _ (rankPiece_locallyClosed hN i) (smooth_hom hN) (stable hN i h3) s.pair

abbrev framedSite : Suitable C (weightedAction hN i h3).groupoid :=
  restricted _ ((rankPiece_locallyClosed hN i).preimage (pairMap hN).left.continuous)
    (RelativeGroup.smooth_hom hN) (stable_change _ (stable hN i h3) (pairFraming hN).comparison) u

abbrev stackInclusion :=
  stackMap (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom
abbrev stackFramedIncl :=
  stackMap (framedSite u i h3) u (weightedInclusion hN i h3).hom
abbrev comparisonMap :=
  stackMap (framedSite u i h3) (projectiveSite s i h3) (compare hN i h3).hom

theorem stack_equivalence :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver
      (quotientStack (framedSite u i h3).realization).p
      (quotientStack (projectiveSite s i h3).realization).p
      (comparisonMap s u i h3).toFunctor) :=
  equivalence_of_cover (realize _ _ (compare hN i h3).hom)
    (unique_sections _ _ (comparison_full hN i h3))
    ((frame_splits hN i).locally_surjective (framedSite u i h3).base
      (framedSite u i h3).objects (projectiveSite s i h3).objects)

theorem stack_square :
    Descent.StackSquare (realize (framedSite u i h3) (projectiveSite s i h3) (compare hN i h3).hom)
      (realize (framedSite u i h3) u (weightedInclusion hN i h3).hom)
      (realize (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom)
      (realize u s.pair (pairFraming hN).comparison.hom) :=
  (squares _ _ _ _ (presentations hN i h3)).stack_square
    (realize_source _ _ _ (projective_source hN i h3))

theorem stack_inclusion_full :
    (stackInclusion s i h3).toFunctor.Full ∧ (stackInclusion s i h3).toFunctor.Faithful :=
  full_stack_map _ _ (projective_full hN i h3)

theorem stack_framed_full :
    (stackFramedIncl u i h3).toFunctor.Full ∧ (stackFramedIncl u i h3).toFunctor.Faithful :=
  full_stack_map _ _ (weighted_full hN i h3)

end NcCubic.Paper.RelativePGL.Stratum
