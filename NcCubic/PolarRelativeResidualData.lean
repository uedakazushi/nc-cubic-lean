/- The reduced, locally Noetherian, unique-point substack criterion.
It is expressed at the level of fibred groupoids, so that it applies
before choosing proofs of algebraicity. -/
module
public import NcCubic.PolarRelativeEssentialImage
public import NcCubic.PolarRelativeSchemeAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackQuotient.Charts (fromScheme)
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {X Y : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (f : X ⟶ Y) (y : Stack.points C S hS _ Y.property)

structure ResidualData : Prop where
  closed : (CatFiberedInGroupoids.homFunctor f).essImage.IsClosedUnderIsomorphisms
  chart : ∃ (T : BigFppfOver C S hS) (a : schemeFibredCategory C S hS T ⟶ imageCFG f),
    Function.Surjective (Stack.pointsMap C S hS _ (schemeFibredCategory C S hS T).property
      (imageCFG f).property a.hom) ∧
    HasPropertyOnSomeSmoothDiagram C S hS (fun _ _ q => Space.IsSmooth C S hS q) a ∧
    IsReduced ((BigFppfOver.toScheme C S hS).obj T) ∧
    IsLocallyNoetherian ((BigFppfOver.toScheme C S hS).obj T)
  point : ∃ z : Stack.points C S hS _ (imageCFG f).property, (∀ w, w = z) ∧
    Stack.pointsMap C S hS _ (imageCFG f).property Y.property (imageInclusion f).hom z = y

theorem residual_data (hf : f.hom.toFunctor.Full) (hg : f.hom.toFunctor.Faithful)
    (hs : Subsingleton (Stack.points C S hS _ X.property))
    (he : Set.range (Stack.pointsMap C S hS _ X.property Y.property f.hom) = {y})
    (T : BigFppfOver C S hS) (a : fibredCategory C S hS (yoneda.obj T) ⟶ X)
    (ha : IsRelativelySmooth C S hS a)
    (ht : Function.Surjective (Stack.pointsMap C S hS _ (fibredCategory C S hS
      (yoneda.obj T)).property X.property a.hom))
    (hr : IsReduced ((BigFppfOver.toScheme C S hS).obj T))
    (hn : IsLocallyNoetherian ((BigFppfOver.toScheme C S hS).obj T)) :
    ResidualData f y := by
  let e := imageEquiv f hf hg
  let b := a ≫ forward (X := X) (Y := imageCFG f) e
  have hb := smooth_forward (Y := imageCFG f) a e ha
  have hu := surjective_forward (Y := imageCFG f) a e ht
  exact ⟨inferInstance,⟨T,fromScheme T b,surjective_fromScheme T b hu,
    smooth_fromScheme T b hb,hr,hn⟩,image_unique f hf hg hs y he⟩

end NcCubic.Paper.RelativeFibre.Descent
