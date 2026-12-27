/- Stackification commutes with this two-fibre product by Stacks
04Y2, applied with the canonical comparison and its vertical cells. -/
module
public import NcCubic.PolarRelativeMap
public import NcCubic.PolarRelativeCovers

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {X Y Z X' Y' Z' : BasedCategory.{1,1} C}

structure Presents (J : GrothendieckTopology C) (i : X ⥤ᵇ X') : Prop where
  source : X.p.IsFiberedInGroupoids
  target : X'.p.IsFiberedInGroupoids
  stack : X'.p.IsStack J
  homs :
    haveI := source.isFibered
    haveI := target.isFibered
    ∀ U (x y : X.p.Fiber U),
      Presheaf.IsLocallyInjective (J.over U) ((target.isFibredOneMorphism i.w).morPresheafMap x y) ∧
      Presheaf.IsLocallySurjective (J.over U) ((target.isFibredOneMorphism i.w).morPresheafMap x y)
  objects : Covers J i

variable {f : X ⥤ᵇ Y} {g : Z ⥤ᵇ Y} {f' : X' ⥤ᵇ Y'} {g' : Z' ⥤ᵇ Y'}
    {i : X ⥤ᵇ X'} {j : Y ⥤ᵇ Y'} {k : Z ⥤ᵇ Z'}
    (α : i.toFunctor ⋙ f'.toFunctor ≅ f.toFunctor ⋙ j.toFunctor)
    (hα : ∀ x, Y'.p.IsHomLift (𝟙 (X.p.obj x)) (α.hom.app x))
    (β : k.toFunctor ⋙ g'.toFunctor ≅ g.toFunctor ⋙ j.toFunctor)
    (hβ : ∀ z, Y'.p.IsHomLift (𝟙 (Z.p.obj z)) (β.hom.app z))

theorem presents_product {J : GrothendieckTopology C}
    (hi : Presents J i) (hj : Presents J j) (hk : Presents J k) :
    Presents J (change α hα β hβ) := by
  have hx := fibred_product f g hi.source hj.source hk.source
  have hy := fibred_product f' g' hi.target hj.target hk.target
  have h₁ (P : (product f g).obj) :
      X'.p.IsHomLift (𝟙 P.base) (𝟙 (i.obj P.x)) :=
    IsHomLift.id ((Functor.congr_obj i.w _).trans P.hx)
  have h₂ (P : (product f g).obj) :
      Z'.p.IsHomLift (𝟙 P.base) (𝟙 (k.obj P.y)) :=
    IsHomLift.id ((Functor.congr_obj k.w _).trans P.hy)
  have h := TwoFibreProductOver.isStackification_of_isStackification
    hi.source hj.source hk.source hi.target hj.target hk.target
    hi.stack hj.stack hk.stack f.w g.w f'.w g'.w i.w j.w k.w
    hi.homs hi.objects hj.homs hj.objects hk.homs hk.objects α hα β hβ
    (H := (change α hα β hβ).toFunctor) (Iso.refl _) h₁ (Iso.refl _) h₂
    (by
      ext P
      change (α.hom.app P.x ≫ j.map P.iso.hom ≫ β.inv.app P.y) ≫ g'.map (𝟙 _) =
        f'.map (𝟙 _) ≫ α.hom.app P.x ≫ j.map P.iso.hom ≫ β.inv.app P.y
      erw [g'.toFunctor.map_id,f'.toFunctor.map_id,Category.comp_id,Category.id_comp])
  obtain ⟨hs,_,hm,ho⟩ := h
  exact ⟨hx,hy,hs,hm,ho⟩

end NcCubic.Paper.RelativeFibre.Descent
