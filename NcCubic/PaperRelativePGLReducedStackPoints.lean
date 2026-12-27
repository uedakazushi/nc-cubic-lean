/- Both reduced quotient stacks realize the same exact-rank subspace
of the stack of pairs. The resulting homeomorphism is induced by
the stack morphism forgetting the generator of the cubic line. -/
module
public import NcCubic.PaperRelativePGLReducedStack

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN) (u : Suitable C (pairPresentation hN))
  (i : Index N) (h3 : 3 ≤ N)

abbrev locus := s.pair.atlas '' rankPiece hN i
abbrev framedLocus := u.atlas '' ((pairMap hN).left ⁻¹' rankPiece hN i)
abbrev onPoints :=
  mapPoints (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom
abbrev onFramedPoints :=
  mapPoints (framedSite u i h3) u (weightedInclusion hN i h3).hom
abbrev comparisonPoints :=
  mapPoints (framedSite u i h3) (projectiveSite s i h3) (compare hN i h3).hom

def projectivePoints : (projectiveSite s i h3).points ≃ₜ locus s i :=
  points _ _ _ (stable hN i h3) s.pair

def framedPoints : (framedSite u i h3).points ≃ₜ framedLocus u i :=
  points _ _ _ (stable_change _ (stable hN i h3) (pairFraming hN).comparison) u

theorem projective_apply (x : (projectiveSite s i h3).points) :
    (projectivePoints s i h3 x).val = onPoints s i h3 x :=
  points_apply _ _ _ (stable hN i h3) s.pair x

theorem framed_apply (x : (framedSite u i h3).points) :
    (framedPoints u i h3 x).val = onFramedPoints u i h3 x :=
  points_apply _ _ _ (stable_change _ (stable hN i h3) (pairFraming hN).comparison) u x

theorem frame_locus : (s.pairHomeo u) '' framedLocus u i = locus s i := by
  have := pair_geometric hN
  have h := (pairMap hN).left.surjective
  change (s.pairHomeo u) '' (u.atlas '' _) = s.pair.atlas '' _
  have he : s.pairHomeo u ∘ u.atlas = s.pair.atlas ∘ (pairMap hN).left :=
    funext (s.pairHomeo_atlas u)
  rw [← Set.image_comp,he,Set.image_comp,Set.image_preimage_eq _ h]

def commonPoints : (framedSite u i h3).points ≃ₜ locus s i :=
  (framedPoints u i h3).trans
    (((s.pairHomeo u).image (framedLocus u i)).trans (Homeomorph.setCongr (frame_locus s u i)))

def comparisonHomeo : (framedSite u i h3).points ≃ₜ (projectiveSite s i h3).points :=
  (commonPoints s u i h3).trans (projectivePoints s i h3).symm

theorem common_apply (x : (framedSite u i h3).points) :
    (commonPoints s u i h3 x).val = s.pairHomeo u (onFramedPoints u i h3 x) :=
  congrArg (s.pairHomeo u) (framed_apply u i h3 x)

theorem commutes (x : (framedSite u i h3).points) :
    onPoints s i h3 (comparisonPoints s u i h3 x) =
      s.pairHomeo u (onFramedPoints u i h3 x) := by
  obtain ⟨y,rfl⟩ := (framedSite u i h3).atlas_onto x
  unfold onPoints comparisonPoints onFramedPoints
  rw [map_atlas,map_atlas,map_atlas,s.pairHomeo_atlas]
  exact congrArg s.pair.atlas (congrArg (fun f : framed hN i ⟶ Pairs N => f.left y)
    (frame_square hN i).w.symm)

theorem comparison_apply (x : (framedSite u i h3).points) :
    comparisonHomeo s u i h3 x = comparisonPoints s u i h3 x := by
  apply (projectivePoints s i h3).injective
  rw [comparisonHomeo,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  exact Subtype.ext ((common_apply s u i h3 x).trans ((commutes s u i h3 x).symm.trans
    (projective_apply s i h3 _).symm))

theorem locus_eq : locus s i = (s.pair.atlas ∘ frameProjection hN) '' piece i := by
  rw [Set.image_comp,rankPiece_image]

theorem projective_embedding : Topology.IsEmbedding (onPoints s i h3) :=
  embedding_pointMap _ _ _ (stable hN i h3) s.pair

theorem framed_embedding : Topology.IsEmbedding (onFramedPoints u i h3) :=
  embedding_pointMap _ _ _ (stable_change _ (stable hN i h3) (pairFraming hN).comparison) u

theorem range_projective : Set.range (onPoints s i h3) = locus s i :=
  range_pointMap _ _ _ (stable hN i h3) s.pair

theorem range_framed : Set.range (onFramedPoints u i h3) = framedLocus u i :=
  range_pointMap _ _ _ (stable_change _ (stable hN i h3) (pairFraming hN).comparison) u

end NcCubic.Paper.RelativePGL.Stratum
