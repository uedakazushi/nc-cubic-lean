/- A 2-fibre product in categories fibred in groupoids, with all
objects algebraic stacks, also satisfies the universal property in
the full bicategory of algebraic stacks. -/
module
public import NcCubic.PolarRelativeTransfer
public import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedBicategory
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open CategoryTheory.Bicategory
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}

section
variable {W X Y Z : AlgebraicStacks.{0,0} C S hS}
    (i : W ⟶ X) (p : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)

def AlgebraicSquare : Prop :=
  ∃ e : i ≫ f ≅ p ≫ g, Nonempty (IsTwoFibreProduct (⟨W,i,p,e⟩ : TwoCommSq f g))

theorem algebraic_square (h : Square i.hom p.hom f.hom g.hom) :
    AlgebraicSquare i p f g := by
  obtain ⟨e,⟨he⟩⟩ := h
  let η : i ≫ f ≅ p ≫ g := InducedBicategory.isoMk e
  exact ⟨η,⟨isTwoFibreProduct_of_underlying (P := ⟨W,i,p,η⟩) he⟩⟩

end

namespace Model
variable {U V : BasedCategory.{1,1} (BigFppfOver C S hS)}
    (a : Model U) (b : Model V)

abbrev algebraic (ha : IsAlgebraicStack.{0,0} C S hS a.small) :
    AlgebraicStacks.{0,0} C S hS := ⟨a.cfg,ha⟩

def stackLeg (f : U ⥤ᵇ V) (ha : IsAlgebraicStack.{0,0} C S hS a.small)
    (hb : IsAlgebraicStack.{0,0} C S hS b.small) : a.algebraic ha ⟶ b.algebraic hb :=
  InducedBicategory.mkHom (a.mor b f)

end Model
end NcCubic.Paper.RelativeFibre.Descent
