/- Exact-rank substacks, with both quotients interpreted as algebraic
stacks and the inclusions interpreted in the sense of Stacks 04YL
and 04YM. Reducedness is the criterion on a smooth scheme atlas
from Stacks 04YF. -/
module
public import NcCubic.PaperRelativePGLReducedSubstack
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionFppfLocalAtTarget
import NcCubic.StackQuotientSliceExistence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
    (v : Suitable C G) (w : Suitable C H) (f : G.Hom H) (S : Set w.points)

structure ReducedEmbedding : Prop where
  dm : v.FiniteTypeDM
  ambientModel : w.HasModel
  reduced : ∀ a : AlgebraicModel v,
    IsReducedStack C Base v.base a.obj ∧ IsLocallyNoetherianStack C Base v.base a.obj
  embedding : Embedded v w f S
  represented : Represented v w f
  immersion : ImmersionTests v w f
  models : ∀ (a : AlgebraicModel v) (b : AlgebraicModel w),
    AlgebraicStacks.IsImmersion C Base v.base (leg v w f a b) ∧ StrictSubstack v w f a b S

theorem reduced_embedding (h : FaithfulCriterion v.base) (hd : v.FiniteTypeDM) (hw : w.HasModel)
    (hr : ReducedModels v) (he : Embedded v w f S) (hi : ImmersionTests v w f) :
    ReducedEmbedding v w f S := by
  have hp := represented v w f h hd.2.1 hw he.2.2.1
  exact ⟨hd,hw,hr,he,hp,hi,fun a b =>
    ⟨⟨hp.2 a b,hi.2 a b⟩,strict_substack v w f a b hd hr he hp hi⟩⟩

variable {N : ℕ} [NeZero N] {hN : 0 < N}
    (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (i : Index N) (h3 : 3 ≤ N)

theorem projective_immersion :
    ImmersionTests (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom := by
  have := Space.isImmersion_isLocalAtTarget_fppf.{0,0} C Base s.pair.base
  exact transfer_tests _ _ _ (projective_tests s i h3)

theorem framed_immersion :
    ImmersionTests (framedSite u i h3) u (weightedInclusion hN i h3).hom := by
  have := Space.isImmersion_isLocalAtTarget_fppf.{0,0} C Base u.base
  exact transfer_tests _ _ _ (framed_tests u i h3)

structure ReducedQuotients : Prop extends Quotients s u i h3 where
  projectiveSubstack :
    ReducedEmbedding (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom (locus s i)
  framedSubstack :
    ReducedEmbedding (framedSite u i h3) u (weightedInclusion hN i h3).hom (framedLocus u i)
  projectiveAtlas :
    ModelData (projectiveSite s i h3) (projectiveDimension N (count i)) (locus s i)
  framedAtlas :
    ModelData (framedSite u i h3) (pairDimension N (count i)) (locus s i)
  dimension : ∃ d : ℕ, topologicalKrullDim (projectiveSite s i h3).points = (d : WithBot ℕ∞) ∧
    topologicalKrullDim (framedSite u i h3).points = (d : WithBot ℕ∞) ∧
    (d : ℤ) = relativeDim N (count i)

theorem reduced_quotients
    (ha : ∀ {G : GroupoidScheme Base} (v : Suitable C G), Smooth G.source.left → v.HasModel)
    (hr : FaithfulCriterion s.pair.base) : ReducedQuotients s u i h3 := by
  obtain ⟨p⟩ := Slice.exists_cover s.pair
    (source_smooth hN (projectivePairAction hN)) (pair_absolute hN)
  have h := projective_dm s i h3 p (ha _ (source_smooth hN (pglAction hN i h3)))
  exact ⟨quotients s u i h3,
    reduced_embedding _ _ _ _ hr h (ha _ (source_smooth hN (projectivePairAction hN)))
      (projective_reduced s i h3) (projective_embedded s i h3) (projective_immersion s i h3),
    reduced_embedding _ _ _ _ hr (framed_dm s u i h3 h)
      (ha _ (RelativeScheme.source_smooth hN (pairAction hN)))
      (framed_reduced u i h3) (framed_embedded u i h3) (framed_immersion u i h3),
    projective_models s i h3,framed_models s u i h3,restricted_dimension s u i h3 p⟩

end NcCubic.Paper.RelativePGL.Stratum
