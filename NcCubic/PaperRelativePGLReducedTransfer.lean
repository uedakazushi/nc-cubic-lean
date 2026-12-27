/- The embedding of the stratum on points is the actual map
induced by its algebraic-model inclusion, with the topology 04Y8.
The identification is natural in the algebraic models. -/
module
public import NcCubic.PaperRelativePGLReducedModels
public import NcCubic.PolarRelativeModelPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
    (v : Suitable C G) (w : Suitable C H)

def modelPoints (a : AlgebraicModel v) := a.data.points
instance (a : AlgebraicModel v) : TopologicalSpace (modelPoints v a) :=
  Stack.pointTopology C Base v.base a.obj.val

def identify (a : AlgebraicModel v) : modelPoints v a ≃ₜ v.points where
  toEquiv := a.data.pointEquiv
  continuous_toFun := by
    have h := Tests.continuous_map a.data.src a.data.tgt a.data.equivBased.functor
    rw [show Tests.topology a.data.src = Stack.pointTopology C Base v.base a.obj.val
      from Tests.topology_eq a.obj.val] at h
    exact h
  continuous_invFun := by
    have h := Tests.continuous_map a.data.tgt a.data.src a.data.equivBased.inverse
    rw [show Tests.topology a.data.src = Stack.pointTopology C Base v.base a.obj.val
      from Tests.topology_eq a.obj.val] at h
    exact h

variable (f : G.Hom H) (a : AlgebraicModel v) (b : AlgebraicModel w)
abbrev onModels : modelPoints v a → modelPoints w b :=
  Stack.pointsMap C Base v.base _ a.data.src b.data.src (leg v w f a b).hom.hom

theorem onModels_eq :
    onModels v w f a b = (identify w b).symm ∘ mapPoints v w f ∘ identify v a :=
  funext (a.data.onPoints_eq b.data (stackMap v w f))

theorem model_embedding (h : Topology.IsEmbedding (mapPoints v w f)) :
    Topology.IsEmbedding (onModels v w f a b) := by
  rw [onModels_eq]
  exact (identify w b).symm.isEmbedding.comp (h.comp (identify v a).isEmbedding)

theorem model_range :
    Set.range (onModels v w f a b) = (identify w b) ⁻¹' Set.range (mapPoints v w f) := by
  rw [onModels_eq,Set.range_comp,Set.range_comp,Homeomorph.image_eq_preimage_symm,
    Homeomorph.symm_symm,(identify v a).surjective.range_eq,Set.image_univ]

theorem model_full (h : (stackMap v w f).toFunctor.Full ∧ (stackMap v w f).toFunctor.Faithful) :
    (leg v w f a b).hom.hom.toFunctor.Full ∧ (leg v w f a b).hom.hom.toFunctor.Faithful :=
  a.data.full_faithful b.data _ h.1 h.2

end NcCubic.Paper.RelativePGL.Stratum
