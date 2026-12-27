/- A full and faithful map is equivalent over the site to the
inclusion of its essential image. Its single point still lies over
the prescribed class after passing to the full subcategory. -/
module
public import NcCubic.PolarRelativeSmoothForward
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.EssentialImageFibered

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open CatFiberedInGroupoids
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {X Y : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (f : X ⟶ Y) (hf : f.hom.toFunctor.Full) (hg : f.hom.toFunctor.Faithful)

abbrev imageCFG := essImageFibered f

def imageInclusion : imageCFG f ⟶ Y := Bicategory.InducedBicategory.mkHom
  (CatFiberedInGroupoids.fullSubcategoryBasedι Y (homFunctor f).essImage)

def imageEquiv : BasedCategory.Equivalence X.val (imageCFG f).val :=
  (StacksRepresentableCFG.equivalenceOverOfIsEquivalence X.property (imageCFG f).property
    (toEssImageBased f).toFunctor (toEssImageBased f).w
    (isEquivalence_toEssImageBased f hf hg)).toBasedEquivalence

theorem image_value (z : Stack.points C S hS _ X.property) :
    Stack.pointsMap C S hS _ (imageCFG f).property Y.property (imageInclusion f).hom
      (StackQuotient.Tests.equiv X.property (imageCFG f).property (imageEquiv f hf hg) z) =
    Stack.pointsMap C S hS _ X.property Y.property f.hom z := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  rfl

include hf hg in
theorem image_unique (hs : Subsingleton (Stack.points C S hS _ X.property))
    (y : Stack.points C S hS _ Y.property)
    (he : Set.range (Stack.pointsMap C S hS _ X.property Y.property f.hom) = {y}) :
    ∃ z : Stack.points C S hS _ (imageCFG f).property, (∀ w, w = z) ∧
      Stack.pointsMap C S hS _ (imageCFG f).property Y.property (imageInclusion f).hom z = y := by
  let e := StackQuotient.Tests.equiv X.property (imageCFG f).property (imageEquiv f hf hg)
  obtain ⟨x,hx⟩ := he.ge (Set.mem_singleton y)
  exact ⟨e x,fun _ => e.surjective.subsingleton.elim _ _,(image_value f hf hg x).trans hx⟩

end NcCubic.Paper.RelativeFibre.Descent
