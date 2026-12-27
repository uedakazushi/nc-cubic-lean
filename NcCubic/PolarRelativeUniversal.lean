/- The 2-terminal cone criterion, with both morphisms from the
apex prescribed. This works in the bicategory of categories fibred
in groupoids over the site. -/
module
public import StacksFrontier.CategoryTheory.TwoFibreProduct.PrecomposeLegs
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CatFiberedInGroupoids
public import StacksFrontier.CategoryTheory.TwoFibreProduct.IsTwoFibreProductOfEquivalence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Bicategory

variable {C : Type 1} [Category.{0} C]
    {W X Y Z : CatFiberedInGroupoids.{0,0,1,1} C}
    (i : W ⟶ X) (p : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)

def Square : Prop :=
  ∃ e : i ≫ f ≅ p ≫ g, Nonempty (IsTwoFibreProduct (⟨W,i,p,e⟩ : TwoCommSq f g))

abbrev canonical := CatFiberedInGroupoids.twoFibreProductSquare.{0,0,1,1} f g

theorem square_of_equiv (u : W.val ⥤ᵇ (canonical f g).pt.val) (hu : u.toFunctor.IsEquivalence)
    (e : i.hom ≅ u.comp (canonical f g).fst.hom)
    (e' : p.hom ≅ u.comp (canonical f g).snd.hom) :
    Square i p f g := by
  let v : W ⟶ (canonical f g).pt := InducedBicategory.mkHom u
  let t := TwoCommSq.PreHom.ofPrecomposeLegs (canonical f g) v i p
    (InducedBicategory.isoMk e) (InducedBicategory.isoMk e')
  exact ⟨_,⟨isTwoFibreProduct_of_isEquivalence_to
    (CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{0,0,1,1} f g) t hu⟩⟩

end NcCubic.Paper.RelativeFibre.Descent
