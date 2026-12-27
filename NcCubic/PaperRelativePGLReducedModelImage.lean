/- Full embeddings of exact-rank quotients, with specified images,
on the stackifications and in every algebraic model of the diagram. -/
module
public import NcCubic.PaperRelativePGLReducedTransfer

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
    (v : Suitable C G) (w : Suitable C H) (f : G.Hom H) (S : Set w.points)

def Embedded : Prop :=
  Nonempty (Bicategory.IsTwoFibreProduct (functorialitySquare.{0,0} (realize v w f))) ∧
    (stackMap v w f).toFunctor.Full ∧ (stackMap v w f).toFunctor.Faithful ∧
    Topology.IsEmbedding (mapPoints v w f) ∧ Set.range (mapPoints v w f) = S ∧
    ∀ (a : AlgebraicModel v) (b : AlgebraicModel w),
      (leg v w f a b).hom.hom.toFunctor.Full ∧ (leg v w f a b).hom.hom.toFunctor.Faithful ∧
      Topology.IsEmbedding (onModels v w f a b) ∧
      Set.range (onModels v w f a b) = (identify w b) ⁻¹' S

theorem embedded (h : SourceCartesian f)
    (hf : (stackMap v w f).toFunctor.Full ∧ (stackMap v w f).toFunctor.Faithful)
    (he : Topology.IsEmbedding (mapPoints v w f)) (hr : Set.range (mapPoints v w f) = S) :
    Embedded v w f S := by
  refine ⟨⟨atlas_square v w f h⟩,hf.1,hf.2,he,hr,?_⟩
  intro a b
  obtain ⟨ht,ht'⟩ := model_full v w f a b hf
  exact ⟨ht,ht',model_embedding v w f a b he,by rw [model_range,hr]⟩

variable {N : ℕ} [NeZero N] {hN : 0 < N}
    (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (i : Index N) (h3 : 3 ≤ N)

theorem projective_embedded :
    Embedded (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom (locus s i) :=
  embedded _ _ _ _ (projective_source hN i h3) (stack_inclusion_full s i h3)
    (projective_embedding s i h3) (range_projective s i h3)

theorem framed_embedded :
    Embedded (framedSite u i h3) u (weightedInclusion hN i h3).hom (framedLocus u i) :=
  embedded _ _ _ _ (weighted_source hN i h3) (stack_framed_full u i h3)
    (framed_embedding u i h3) (range_framed u i h3)

end NcCubic.Paper.RelativePGL.Stratum
