/- Passing to the literal full subcategory cut out by the essential
image preserves the immersion property and gives another algebraic
model of the stratum. -/
module
public import NcCubic.PaperRelativePGLReducedRepresentation
public import NcCubic.PolarRelativeImageStack
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
open RelativeFibre.Descent (imageEquiv imageOver imageCFG imageInclusion rightIso)
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
section
variable {hB : C.Contains Base} {X Y : AlgebraicStacks.{0,0} C Base hB} (j : X ⟶ Y)
    (hf : j.hom.hom.toFunctor.Full) (hg : j.hom.hom.toFunctor.Faithful)
include hf hg

theorem image_immersion (hr : Stack.IsRepresentableByAlgebraicSpaces C Base hB j.hom.hom)
    (hi : Stack.IsImmersion C Base hB j.hom) :
    Stack.IsRepresentableByAlgebraicSpaces C Base hB (imageInclusion j.hom).hom ∧
      Stack.IsImmersion C Base hB (imageInclusion j.hom) := by
  let e := imageEquiv j.hom hf hg
  let k := imageInclusion j.hom
  have : e.inverse.toFunctor.IsEquivalence := e.equiv.isEquivalence_inverse
  have : (BasedFunctor.id Y.val.val).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 Y.val.val.obj).IsEquivalence
  let α : e.inverse.comp j.hom.hom ≅ k.hom.comp (BasedFunctor.id Y.val.val) :=
    rightIso e.counitIso k.hom
  exact ⟨(isRepresentableByAlgebraicSpaces_iff_of_equivalences C Base hB
    k.hom j.hom.hom e.inverse (BasedFunctor.id Y.val.val) α).mp hr,
    relativeProperty_of_equivalences C Base hB (Space.immersionProperty C Base hB)
      k.hom j.hom.hom e.inverse (BasedFunctor.id Y.val.val) α hi⟩

end

variable (v : Suitable C G) (w : Suitable C H) (f : G.Hom H)
    (a : AlgebraicModel v) (b : AlgebraicModel w) (hf : (leg v w f a b).hom.hom.toFunctor.Full)
    (hg : (leg v w f a b).hom.hom.toFunctor.Faithful)

def imageModel : AlgebraicModel v where
  data := a.data.replace (U := imageCFG (leg v w f a b).hom)
    (imageOver (leg v w f a b).hom hf hg).symm
  algebraic := (isAlgebraicStack_iff_of_equivalence C Base v.base
    (imageEquiv (leg v w f a b).hom hf hg)).mp a.algebraic

abbrev strictMap : modelPoints v (imageModel v w f a b hf hg) → modelPoints w b :=
  Stack.pointsMap C Base v.base _ _ b.data.src (imageInclusion (leg v w f a b).hom).hom

theorem strict_eq :
    strictMap v w f a b hf hg = onModels v w f (imageModel v w f a b hf hg) b :=
  Stack.pointsMap_eq_of_basedNatTrans C Base v.base _
    (imageModel v w f a b hf hg).data.src b.data.src
    (Descent.imageIso (leg v w f a b).hom hf hg).inv.hom

theorem strict_embedding (S : Set w.points) (h : Embedded v w f S) :
    Topology.IsEmbedding (strictMap v w f a b hf hg) ∧
      Set.range (strictMap v w f a b hf hg) = (identify w b) ⁻¹' S := by
  rw [strict_eq]
  exact (h.2.2.2.2.2 (imageModel v w f a b hf hg) b).2.2

end NcCubic.Paper.RelativePGL.Stratum
