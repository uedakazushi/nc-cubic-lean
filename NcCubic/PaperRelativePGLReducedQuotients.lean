/- Independent presentation theorem for the reduced exact-rank strata.
Their two quotient stacks sit in a commutative square with the ambient
quotients and map homeomorphically to the prescribed subspaces. -/
module
public import NcCubic.PaperRelativePGLReducedStackPoints
public import NcCubic.PaperRelativePGLReducedGeometry

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN) (u : Suitable C (pairPresentation hN))
  (i : Index N) (h3 : 3 ≤ N)

structure Quotients : Prop where
  geometry : Geometry hN i h3
  projectiveFull :
    (stackInclusion s i h3).toFunctor.Full ∧ (stackInclusion s i h3).toFunctor.Faithful
  framedFull :
    (stackFramedIncl u i h3).toFunctor.Full ∧ (stackFramedIncl u i h3).toFunctor.Faithful
  equivalence : Nonempty (CategoryTheory.Functor.IsEquivalenceOver
    (quotientStack (framedSite u i h3).realization).p
    (quotientStack (projectiveSite s i h3).realization).p
    (comparisonMap s u i h3).toFunctor)
  stackSquare :
    Descent.StackSquare (realize (framedSite u i h3) (projectiveSite s i h3) (compare hN i h3).hom)
      (realize (framedSite u i h3) u (weightedInclusion hN i h3).hom)
      (realize (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom)
      (realize u s.pair (pairFraming hN).comparison.hom)
  projectiveEmbedding : Topology.IsEmbedding (onPoints s i h3)
  framedEmbedding : Topology.IsEmbedding (onFramedPoints u i h3)
  projectiveRange : Set.range (onPoints s i h3) = s.pair.atlas '' rankPiece hN i
  framedRange : Set.range (onFramedPoints u i h3) = u.atlas '' ((pairMap hN).left ⁻¹' rankPiece hN i)
  locusEq : locus s i = (s.pair.atlas ∘ frameProjection hN) '' piece i
  projectivePoints :
    ∃ e : (projectiveSite s i h3).points ≃ₜ locus s i,
      ∀ x, (e x).val = onPoints s i h3 x
  commonPoints :
    ∃ e : (framedSite u i h3).points ≃ₜ locus s i,
      ∀ x, (e x).val = s.pairHomeo u (onFramedPoints u i h3 x)
  comparisonPoints :
    ∃ e : (framedSite u i h3).points ≃ₜ (projectiveSite s i h3).points,
      ∀ x, e x = Stratum.comparisonPoints s u i h3 x
  commutes : ∀ x, onPoints s i h3 (Stratum.comparisonPoints s u i h3 x) =
      s.pairHomeo u (onFramedPoints u i h3 x)

theorem quotients : Quotients s u i h3 where
  geometry := geometry hN i h3
  projectiveFull := stack_inclusion_full s i h3
  framedFull := stack_framed_full u i h3
  equivalence := stack_equivalence s u i h3
  stackSquare := stack_square s u i h3
  projectiveEmbedding := projective_embedding s i h3
  framedEmbedding := framed_embedding u i h3
  projectiveRange := range_projective s i h3
  framedRange := range_framed u i h3
  locusEq := locus_eq s i
  projectivePoints :=
    ⟨projectivePoints s i h3,projective_apply s i h3⟩
  commonPoints :=
    ⟨commonPoints s u i h3,common_apply s u i h3⟩
  comparisonPoints := ⟨comparisonHomeo s u i h3,comparison_apply s u i h3⟩
  commutes := commutes s u i h3

theorem exists_quotients (hN : 0 < N) (h3 : 3 ≤ N) :
    ∃ (C : BigFppfSite.{0}) (s : Supports C hN) (u : Suitable C (pairPresentation hN)),
      ∀ i : Index N, Quotients s u i h3 := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨C,t,s,-⟩ := exists_common hN ∅
    exact ⟨C,s,t.pair,fun i => quotients s t.pair i h3⟩

end NcCubic.Paper.RelativePGL.Stratum
