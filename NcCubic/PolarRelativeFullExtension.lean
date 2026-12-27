/- Full faithfulness of a morphism of presentations descends
through stackification, by the local hom criterion of Stacks 04WQ. -/
module
public import NcCubic.PolarRelativeUnique

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor.Stackification
variable {C : Type 1} [Category.{0} C] {X Y X' Y' : BasedCategory.{1,1} C}
    {i : X ⥤ᵇ X'} {j : Y ⥤ᵇ Y'} {f : X ⥤ᵇ Y} {g : X' ⥤ᵇ Y'}
    {J : GrothendieckTopology C}

theorem bijective_homs [X.p.IsFibered] [Y.p.IsFibered]
    (h : X.p.IsFibredOneMorphism Y.p f.toFunctor)
    (hf : f.toFunctor.Full) (hk : f.toFunctor.Faithful)
    {U : C} (a b : X.p.Fiber U) (u : (Over U)ᵒᵖ) :
    Function.Bijective ((h.morPresheafMap a b).app u) := by
  let e := h.mapPullbackFiberIso a u.unop.hom
  let d := h.mapPullbackFiberIso b u.unop.hom
  have hw : ⇑((h.morPresheafMap a b).app u) =
      (e.symm.homCongr d.symm) ∘ (fiberFunctorOfCompEq h.comp_eq u.unop.left).map := rfl
  rw [hw]
  exact (e.symm.homCongr d.symm).bijective.comp
    ((CategoryTheory.Functor.FullyFaithful.nonempty_iff_map_bijective _).mp
      (fullyFaithful_fiberFunctorOfCompEq h.comp_eq hf hk u.unop.left) _ _)

theorem full_extension (hi : Presents J i) (hj : Presents J j)
    (hf : f.toFunctor.Full) (hk : f.toFunctor.Faithful)
    (α : i.toFunctor ⋙ g.toFunctor ≅ f.toFunctor ⋙ j.toFunctor)
    (hα : ∀ x, Y'.p.IsHomLift (𝟙 (X.p.obj x)) (α.hom.app x)) :
    g.toFunctor.Full ∧ g.toFunctor.Faithful := by
  have := hi.source.isFibered
  have := hi.target.isFibered
  have := hj.source.isFibered
  have := hj.target.isFibered
  have I := hi.target.isFibredOneMorphism i.w
  have K := hj.target.isFibredOneMorphism j.w
  have F := hj.source.isFibredOneMorphism f.w
  have G := hj.target.isFibredOneMorphism g.w
  have h := isLocallyBijective_morPresheafMap_of_natIso I G J (F.comp K) α hα (by
    intro U a b
    rw [← IsFibredOneMorphism.morPresheafMap_comp F K a b]
    have hbij := bijective_homs F hf hk a b
    have : Presheaf.IsLocallyInjective (J.over U) (F.morPresheafMap a b) :=
      Presheaf.isLocallyInjective_of_injective _ _ fun u => (hbij u).1
    have : Presheaf.IsLocallySurjective (J.over U) (F.morPresheafMap a b) :=
      Presheaf.isLocallySurjective_of_surjective _ _ fun u => (hbij u).2
    obtain ⟨_,_⟩ := hj.homs U ((fiberFunctorOfCompEq f.w U).obj a)
      ((fiberFunctorOfCompEq f.w U).obj b)
    exact ⟨inferInstance,inferInstance⟩)
  have ho := (covers_iff J i).mp hi.objects
  exact ⟨full_of_extension I G J hi.homs ho h hi.stack.isMorSheaf hj.stack.isMorSheaf,
    faithful_of_extension I G J hi.homs ho h hi.stack.isMorSheaf hj.stack.isMorSheaf⟩

end NcCubic.Paper.RelativeFibre.Descent
