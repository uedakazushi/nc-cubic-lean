/- A property of a slice of a quotient atlas can be checked after
pulling back to the whole atlas. We use Stacks 045D, and retain the
particular maps to the arrow and object schemes in the pullback. -/
module
public import StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategoryTwoFibreProduct
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyDescent
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Pasting

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
variable {X Y : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}

def LocalLifts (g : Y ⟶ X) : Prop :=
  ∀ (V : BigFppfOver C S hS) (y : X.val.p.Fiber V),
    ∃ W ∈ BigFppfOver.topology C S hS V,
      ∀ ⦃U : BigFppfOver C S hS⦄ ⦃k : U ⟶ V⦄, W.arrows k →
        ∃ z : Y.val.obj, ∃ φ : g.hom.obj z ⟶ y.1, X.val.p.IsHomLift k φ

variable {R U Z D : (BigFppfOver C S hS)ᵒᵖ ⥤ Type}
    (s t : R ⟶ U) (π : fibredCategory C S hS U ⟶ X)
    (α : (associatedMap C S hS s).1 ≫ π ≅ (associatedMap C S hS t).1 ≫ π)

def relation : Bicategory.TwoCommSq π π where
  pt := fibredCategory C S hS R
  fst := (associatedMap C S hS s).1
  snd := (associatedMap C S hS t).1
  iso := α

theorem relative (hπ : LocalLifts π)
    (h : Bicategory.IsTwoFibreProduct (relation s t π α))
    {a : D ⟶ R} {b : D ⟶ Z} {i : Z ⟶ U} (hs : IsPullback a b s i)
    (P : MorphismProperty (AlgebraicSpaces C S hS)) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{0,0} C S hS)]
    (hp : RelativeProperty C S hS P (associatedMap C S hS (a ≫ t)).1) :
    RelativeProperty C S hS P ((associatedMap C S hS i).1 ≫ π) := by
  let A := relation s t π α
  let B := fibredCategorySquare hs.flip.w
  have hB := isTwoFibreProduct_fibredCategorySquare hs.flip
  have ht := Bicategory.isTwoFibreProduct_pasteFst A h B hB
  rw [associatedMap_comp] at hp
  exact relativeProperty_of_baseChange.{0,0,1,0} C S hS _ _ _ P _ π
    (A.pasteFst B).swap (Bicategory.isTwoFibreProduct_swap ht) hπ hp

end NcCubic.Paper.StackQuotient.Charts
