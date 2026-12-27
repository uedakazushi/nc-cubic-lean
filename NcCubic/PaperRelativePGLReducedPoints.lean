/- The map of quotient stacks for an invariant locally closed
subset is fully faithful. On points it induces the homeomorphism
with the corresponding stratum, including its subspace topology. -/
module
public import NcCubic.PaperRelativePGLReducedChart
public import NcCubic.PaperRelativePGLReducedSite
public import NcCubic.PaperRelativePGLReducedComparison
public import NcCubic.PolarRelativeAtlasPoint
public import NcCubic.PolarRelativeFullStack
public import NcCubic.StackQuotientHomeo

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme StackQuotient RelativeFibre
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] StackQuotient.Suitable.pointTopology
variable {G X : Over Base} [GrpObj G] {a : PointAction G X}
  (S : Set X.left) (h : IsLocallyClosed S)
  (hs : Smooth G.hom) (ht : Stable S a)
  {C : BigFppfSite.{0}} (u : Suitable C a.groupoid)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev restricted := suitable S h hs ht u
abbrev pointMap := mapPoints (restricted S h hs ht u) u (embedding S h a hs ht).hom
abbrev stackEmbedding := stackMap (restricted S h hs ht u) u (embedding S h a hs ht).hom

theorem stack_full :
    (stackEmbedding S h hs ht u).toFunctor.Full ∧
    (stackEmbedding S h hs ht u).toFunctor.Faithful :=
  full_stack_map _ _ (full S h hs ht)

theorem smooth_source (a : PointAction G X) (hs : Smooth G.hom) :
    Smooth a.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @Smooth) (action_square G X) hs

def points : (restricted S h hs ht u).points ≃ₜ (u.atlas '' S) :=
  (restricted S h hs ht u).homeo.symm.trans
    (chart S h hs ht (u.atlas_chart (smooth_source a hs))).homeo

theorem points_apply (x : (restricted S h hs ht u).points) :
    (points S h hs ht u x).val = pointMap S h hs ht u x := by
  obtain ⟨t,rfl⟩ := (restricted S h hs ht u).atlas_onto x
  change (points S h hs ht u _).val = mapPoints _ _ _ _
  rw [map_atlas,points,Homeomorph.trans_apply,← Suitable.homeo_proj,
    Homeomorph.symm_apply_apply]
  rfl

theorem range_pointMap : Set.range (pointMap S h hs ht u) = u.atlas '' S := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    rw [← points_apply]
    exact Subtype.property _
  intro y hy
  obtain ⟨x,hx⟩ := (points S h hs ht u).surjective ⟨y,hy⟩
  exact ⟨x,(points_apply S h hs ht u x).symm.trans (congrArg Subtype.val hx)⟩

theorem embedding_pointMap : Topology.IsEmbedding (pointMap S h hs ht u) := by
  have he : pointMap S h hs ht u = Subtype.val ∘ points S h hs ht u :=
    funext fun x => (points_apply S h hs ht u x).symm
  rw [he]
  exact Topology.IsEmbedding.subtypeVal.comp (points S h hs ht u).isEmbedding

end NcCubic.Paper.RelativePGL.Stratum
