/- Geometric meaning of the stratum for arbitrary algebraic models:
Stacks 04Y8 on their point spaces and the smooth atlas with integral
source of known dimension. -/
module
public import NcCubic.PaperRelativePGLReducedAtlas
public import NcCubic.PaperRelativePGLReducedQuotients

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : BigFppfSite.{0}} {G : GroupoidScheme Base}
    (H : Suitable C G) {Y : Type*} [TopologicalSpace Y] (d : ℕ)

def ModelData (T : Set Y) : Prop :=
  ∀ (X : AlgebraicStacks.{0,0} C Base H.base)
    (_ : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p),
    AlgebraicStacks.IsFiniteType C Base H.base (structureMorphism C Base H.base X) ∧
    Nonempty (@Homeomorph (Stack.points C Base H.base X.val.val X.val.property) T
      (Stack.pointTopology C Base H.base X.val) inferInstance) ∧
    ∃ (U : BigFppfOver C Base H.base) (f : schemeStack.{0,0} C Base H.base U ⟶ X),
      Stack.IsSurjective C Base H.base f ∧
      Stack.HasPropertyOnSomeSmoothDiagram C Base H.base
        (fun _ _ h => Space.IsSmooth C Base H.base h) f.hom ∧
      let Z := (BigFppfOver.toScheme C Base H.base).obj U
      IsReduced Z ∧ IrreducibleSpace Z ∧ topologicalKrullDim Z = (d : WithBot ℕ∞)

theorem model_data {T : Set Y} (hs : Smooth G.source.left) (hf : FiniteBase G.objects)
    (hr : IsReduced G.objects.left) (hi : IrreducibleSpace G.objects.left)
    (hd : topologicalKrullDim G.objects.left = (d : WithBot ℕ∞)) (e : H.points ≃ₜ T) :
    ModelData H d T := by
  intro X a
  let _ : TopologicalSpace (Stack.points C Base H.base X.val.val X.val.property) :=
    Stack.pointTopology C Base H.base X.val
  exact ⟨H.finite_models hs hf X a,⟨(H.pointsOfModel X a).trans e⟩,
    property H X a hs (fun Z => IsReduced Z ∧ IrreducibleSpace Z ∧
      topologicalKrullDim Z = (d : WithBot ℕ∞)) ⟨hr,hi,hd⟩⟩

variable {N : ℕ} [NeZero N] {hN : 0 < N}
    (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (i : Index N) (h3 : 3 ≤ N)

theorem projective_models :
    ModelData (projectiveSite s i h3) (projectiveDimension N (count i)) (locus s i) :=
  model_data _ _ (source_smooth hN (pglAction hN i h3)) (projective_finite hN i)
    (geometry hN i h3).projectiveReduced (projective_irreducible hN i h3)
    (projective_dimension hN i h3) (projectivePoints s i h3)

theorem framed_models :
    ModelData (framedSite u i h3) (pairDimension N (count i)) (locus s i) :=
  model_data _ _ (RelativeScheme.source_smooth hN (weightedAction hN i h3))
    (framed_finite hN i) (geometry hN i h3).framedReduced (framed_irreducible hN i h3)
    (framed_dimension hN i) (commonPoints s u i h3)

end NcCubic.Paper.RelativePGL.Stratum
