/- A relatively smooth chart from the category of elements of a
representable presheaf gives a smooth chart from the scheme stack.
The identity of the representing space is the upper map in 06FM. -/
module
public import NcCubic.PolarRelativeTransfer
public import NcCubic.StackQuotientTransport
public import NcCubic.StackQuotientSchemeAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRepresented

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    (T : BigFppfOver C S hS)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (a : fibredCategory C S hS (yoneda.obj T) ⟶ X)

open StackQuotient.Charts (elements fromScheme)

private theorem associated_id (F : (BigFppfOver C S hS)ᵒᵖ ⥤ Type) :
    Nonempty ((associatedMap C S hS (𝟙 F)).1 ≅ 𝟙 (fibredCategory C S hS F)) := by
  let e := StacksRepresentableCFG.EquivalenceOver.refl
    (fibredCategory C S hS F).val.p
  have t := nonempty_twoIso_equivalenceOverInvMap C S hS F F e e
    (equivalenceOverInvMap C S hS (𝒳 := fibredCategory C S hS F) F e)
  rw [representingMap_equivalenceOverInvMap] at t
  exact t

theorem smooth_fromScheme (ha : IsRelativelySmooth C S hS a) :
    HasPropertyOnSomeSmoothDiagram C S hS (fun _ _ f => Space.IsSmooth C S hS f)
      (fromScheme T a) := by
  let h := isAlgebraicSpace_yoneda C S hS T
  let e := PresheafOfCategories.sliceElementsEquivalenceOver T
  let b := equivalenceOverInvMap C S hS (𝒳 := schemeFibredCategory C S hS T) (yoneda.obj T) e
  refine ⟨_,_,h,h,b,a,𝟙 _,?_,isRelativelySmooth_equivalenceOverInvMap C S hS
    (𝒳 := schemeFibredCategory C S hS T) (yoneda.obj T) h e,
    isSurjectiveOnObjects_equivalenceOverInvMap C S hS
      (𝒳 := schemeFibredCategory C S hS T) (yoneda.obj T) e,ha,Space.isSmooth_id C S hS h⟩
  obtain ⟨k⟩ := associated_id (yoneda.obj T)
  exact ⟨Bicategory.whiskerRightIso k a ≪≫ Bicategory.InducedBicategory.isoMk
    (rightIso (elements T).counitIso.symm a.hom)⟩

theorem surjective_fromScheme
    (ha : Function.Surjective (Stack.pointsMap C S hS _ (fibredCategory C S hS
      (yoneda.obj T)).property X.property a.hom)) :
    Function.Surjective (Stack.pointsMap C S hS _ (schemeFibredCategory C S hS T).property
      X.property (fromScheme T a).hom) := by
  intro z
  obtain ⟨x,rfl⟩ := ha z
  obtain ⟨y,rfl⟩ := (StackQuotient.Tests.equiv
    (schemeFibredCategory C S hS T).property (fibredCategory C S hS (yoneda.obj T)).property
    (elements T)).surjective x
  obtain ⟨w,rfl⟩ := Quotient.exists_rep y
  exact ⟨Quotient.mk _ w,rfl⟩

end NcCubic.Paper.RelativeFibre.Descent
