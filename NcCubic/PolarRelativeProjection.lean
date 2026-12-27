/- Projection to each side of the canonical 2-fibre product
commutes, up to a vertical 2-isomorphism, with the original maps. -/
module
public import NcCubic.PolarRelativeCancel
public import NcCubic.PolarRelativePreExact

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false


variable {C : Type 1} [Category.{0} C] {A W X P : BasedCategory.{1,1} C}
    {J : GrothendieckTopology C} {i : A ⥤ᵇ W} {f : W ⥤ᵇ X} {e : W ⥤ᵇ P}
    {k : A ⥤ᵇ P}

theorem projection_iso (hi : Presents J i) (hx : X.p.IsFiberedInGroupoids) (hs : X.p.IsStack J)
    (π : P ⥤ᵇ X) (α : i.toFunctor ⋙ e.toFunctor ≅ k.toFunctor)
    (hα : ∀ a, P.p.IsHomLift (𝟙 (A.p.obj a)) (α.hom.app a))
    (β : i.toFunctor ⋙ f.toFunctor ≅ k.toFunctor ⋙ π.toFunctor)
    (hβ : ∀ a, X.p.IsHomLift (𝟙 (A.p.obj a)) (β.hom.app a)) :
    Nonempty (e.comp π ≅ f) := by
  refine cancel_restrict hi hx hs (isoWhiskerRight α π.toFunctor ≪≫ β.symm) ?_
  intro a
  have := hα a
  have ha := isHomLift_map_of_comp_eq π.w (𝟙 (A.p.obj a)) (α.hom.app a)
  have : X.p.IsHomLift (𝟙 (A.p.obj a)) (β.app a).hom := hβ a
  have hb := IsHomLift.lift_id_inv X.p (A.p.obj a) (β.app a)
  exact isHomLift_id_comp X.p _ _ ha hb

end NcCubic.Paper.RelativeFibre.Descent
