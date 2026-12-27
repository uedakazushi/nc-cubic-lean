/- Descent after replacing one leg by a represented stack. The unit
and counit of the equivalence over the base provide the vertical
2-cells on the two legs. -/
module
public import NcCubic.PolarRelativeEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false


variable {C : Type 1} [Category.{0} C] {X Y Z : BasedCategory.{1,1} C}
    {i : X ⥤ᵇ Y} (e : CategoryTheory.Functor.IsEquivalenceOver X.p Y.p i.toFunctor)

def inverse : Y ⥤ᵇ X := ⟨e.inv,e.inv_over⟩

def inverse_equiv :
    CategoryTheory.Functor.IsEquivalenceOver Y.p X.p (inverse e).toFunctor :=
  ⟨_,i.w,e.counitIso,e.unitIso,e.counit_vertical,e.unit_vertical⟩

def inverse_cell (p : Y ⥤ᵇ Z) :
    (inverse e).toFunctor ⋙ (i.comp p).toFunctor ≅ p.toFunctor :=
  CategoryTheory.Functor.isoWhiskerRight e.counitIso p.toFunctor

theorem inverse_vertical (p : Y ⥤ᵇ Z) (y : Y.obj) :
    Z.p.IsHomLift (𝟙 (Y.p.obj y)) ((inverse_cell e p).hom.app y) := by
  have hy := e.counit_vertical y
  change Y.p.IsHomLift (𝟙 (Y.p.obj (i.obj ((inverse e).obj y)))) _ at hy
  have hv : Y.p.obj (i.obj ((inverse e).obj y)) = Y.p.obj y :=
    (Functor.congr_obj i.w _).trans (Functor.congr_obj (inverse e).w _)
  rw [hv] at hy
  exact isHomLift_map_of_comp_eq p.w (𝟙 (Y.p.obj y)) (e.counitIso.hom.app y)

end NcCubic.Paper.RelativeFibre.Descent
