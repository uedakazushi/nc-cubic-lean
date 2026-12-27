/- The actual strictly full subcategory of the ambient algebraic
stack. All point-space claims use its canonical inclusion. -/
module
public import NcCubic.PaperRelativePGLReducedImage
public import StacksFrontier.AlgebraicGeometry.Stacks.ResidualGerbe

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
    (v : Suitable C G) (w : Suitable C H) (f : G.Hom H)
    (a : AlgebraicModel v) (b : AlgebraicModel w)

abbrev imageProperty : ObjectProperty b.obj.val.val.obj :=
  (CatFiberedInGroupoids.homFunctor (leg v w f a b).hom).essImage

abbrev imageStack
    (ha : IsAlgebraicStack.{0,0} C Base w.base
      (fullSubcategoryBased b.obj (imageProperty v w f a b))) :=
  fullSubcategoryAlgebraicStack b.obj (imageProperty v w f a b) ha

abbrev imageInclusion
    (ha : IsAlgebraicStack.{0,0} C Base w.base
      (fullSubcategoryBased b.obj (imageProperty v w f a b))) :=
  fullSubcategoryInclusion b.obj (imageProperty v w f a b) ha

def StrictSubstack (S : Set w.points) : Prop :=
  IsLocallyClosedSubstack b.obj (imageProperty v w f a b) ∧
    ∃ ha : IsAlgebraicStack.{0,0} C Base w.base
      (fullSubcategoryBased b.obj (imageProperty v w f a b)),
      IsReducedStack C Base w.base (imageStack v w f a b ha) ∧
      IsLocallyNoetherianStack C Base w.base (imageStack v w f a b ha) ∧
      IsDeligneMumfordStackUniv.{0,0} C Base w.base (imageStack v w f a b ha).val.val ∧
      AlgebraicStacks.IsFiniteType C Base w.base
        (structureMorphism C Base w.base (imageStack v w f a b ha)) ∧
      AlgebraicStacks.IsImmersion C Base w.base (imageInclusion v w f a b ha) ∧
      (∃ e : a.obj ⟶ imageStack v w f a b ha,
        e ≫ imageInclusion v w f a b ha = leg v w f a b ∧ e.hom.hom.toFunctor.IsEquivalence) ∧
      let X := (imageStack v w f a b ha).val
      letI := Stack.pointTopology C Base w.base X
      let g : Stack.points C Base w.base X.val X.property → modelPoints w b :=
        Stack.pointsMap C Base w.base _ _ b.data.src (imageInclusion v w f a b ha).hom.hom
      Topology.IsEmbedding g ∧ Set.range g = (identify w b) ⁻¹' S

theorem strict_substack {S : Set w.points} (hd : v.FiniteTypeDM) (hr : ReducedModels v)
    (he : Embedded v w f S) (hp : Represented v w f) (hi : ImmersionTests v w f) :
    StrictSubstack v w f a b S := by
  obtain ⟨hf,hg,-⟩ := he.2.2.2.2.2 a b
  let d := imageModel v w f a b hf hg
  have ha : IsAlgebraicStack.{0,0} C Base w.base
      (fullSubcategoryBased b.obj (imageProperty v w f a b)) := d.algebraic
  have ht : AlgebraicStacks.IsImmersion C Base w.base (imageInclusion v w f a b ha) :=
    image_immersion (leg v w f a b) hf hg (hp.2 a b) (hi.2 a b)
  exact ⟨⟨inferInstance,ha,ht⟩,ha,(hr d).1,(hr d).2,d.dm hd.1,
    d.finiteType hd.2.2,ht,⟨Descent.factor (leg v w f a b) ha,rfl,
      Descent.factor_equiv _ _ hf hg⟩,strict_embedding v w f a b hf hg S he⟩

end NcCubic.Paper.RelativePGL.Stratum
