/- Isomorphic restrictions to a presentation give isomorphic
maps on the stack. We use full faithfulness of restriction, 04W9. -/
module
public import NcCubic.PolarRelativeUnique
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalPropertyUniqueness

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor.Stackification

variable {C : Type 1} [Category.{0} C] {A X Y : BasedCategory.{1,1} C}
    {J : GrothendieckTopology C} {i : A ⥤ᵇ X} {f g : X ⥤ᵇ Y}

theorem cancel_restrict (hi : Presents J i)
    (hy : Y.p.IsFiberedInGroupoids) (hs : Y.p.IsStack J)
    (α : i.toFunctor ⋙ f.toFunctor ≅ i.toFunctor ⋙ g.toFunctor)
    (hα : ∀ a, Y.p.IsHomLift (𝟙 (A.p.obj a)) (α.hom.app a)) :
    Nonempty (f ≅ g) := by
  have := hi.source.isFibered
  have := hi.target.isFibered
  have := hy.isFibered
  have I := hi.target.isFibredOneMorphism i.w
  let F : FibredMor X.p Y.p := ⟨f.toFunctor,hy.isFibredOneMorphism f.w⟩
  let G : FibredMor X.p Y.p := ⟨g.toFunctor,hy.isFibredOneMorphism g.w⟩
  let R := restrictMor (q := Y.p) I
  have : R.IsEquivalence := restrict_isEquivalence I hi.homs hs.isMorSheaf
    ((covers_iff J i).mp hi.objects) hs.hasEffectiveDescent
  let e : R.obj F ≅ R.obj G := FibredMor.isoMk α hα
  let b : F ≅ G := R.preimageIso e
  let t : f.toFunctor ≅ g.toFunctor :=
    ⟨b.hom.trans,b.inv.trans,
      congrArg FibredMor.Hom.trans b.hom_inv_id,congrArg FibredMor.Hom.trans b.inv_hom_id⟩
  exact ⟨BasedNatIso.mkNatIso t b.hom.isHomLift⟩

end NcCubic.Paper.RelativeFibre.Descent
