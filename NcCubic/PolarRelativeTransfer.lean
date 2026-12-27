/- Bicategorical transport of a pullback to the small models, with
all four maps fixed. -/
module
public import NcCubic.PolarRelativeReindex
public import NcCubic.PolarRelativeUniversal
public import StacksFrontier.CategoryTheory.Sites.Stackification.TransportAlongEquivalenceOver

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace Model
variable {C : Type 1} [Category.{0} C] {X Y Z W : BasedCategory.{1,1} C}
  (a : Model X) (b : Model Y) (c : Model Z) (d : Model W)

abbrev cfg : CatFiberedInGroupoids.{0,0,1,1} C := ⟨a.small,a.src⟩

def mor (f : X ⥤ᵇ Z) : a.cfg ⟶ c.cfg :=
  Bicategory.InducedBicategory.mkHom (a.leg c f)

theorem square (i : W ⥤ᵇ X) (p : W ⥤ᵇ Y) (f : X ⥤ᵇ Z) (g : Y ⥤ᵇ Z)
    (u : W ⥤ᵇ product f g)
    (hu : CategoryTheory.Functor.IsEquivalenceOver W.p (product f g).p u.toFunctor)
    (e : u.comp (first f g) ≅ i)
    (e' : u.comp (second f g) ≅ p) :
    Square (d.mor a i) (d.mor b p) (a.mor c f) (b.mor c g) :=
  square_of_equiv _ _ _ _ (d.leg (a.prodModel b c f g) u)
    (legEquiv _ _ _ hu.toEquivalence.isEquivalence_functor)
    (legCone (a.prodModel b c f g) a d u (first f g) i _ e (a.fstIso b c f g))
    (legCone (a.prodModel b c f g) b d u (second f g) p _ e' (a.sndIso b c f g))

end Model
end NcCubic.Paper.RelativeFibre.Descent
