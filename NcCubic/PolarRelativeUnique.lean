/- An equivalence of prestacks induces the equivalence of the two
stackifications, together with the cell identifying the presentations. -/
module
public import NcCubic.PolarRelativeDescent
public import StacksFrontier.CategoryTheory.Sites.Stackification.TransportAlongEquivalenceOver
public import StacksFrontier.CategoryTheory.Sites.Stackification.Uniqueness

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor.Stackification
variable {C : Type 1} [Category.{0} C] {X Y Z : BasedCategory.{1,1} C}
    {J : GrothendieckTopology C}

theorem presents_precomp {i : Y ⥤ᵇ Z} (hi : Presents J i) (e : X ⥤ᵇ Y)
    (hx : X.p.IsFiberedInGroupoids) (he : CategoryTheory.Functor.IsEquivalenceOver X.p Y.p e.toFunctor) :
    Presents J (e.comp i) := by
  have := hx.isFibered
  have := hi.source.isFibered
  have := hi.target.isFibered
  have h := isLocallyBijective_morPresheafMap_comp_of_isEquivalenceOver
    (hi.source.isFibredOneMorphism e.w) he (hi.target.isFibredOneMorphism i.w)
    J hi.homs ((covers_iff J i).mp hi.objects)
  exact ⟨hx,hi.target,hi.stack,h.1,(covers_iff J (e.comp i)).mpr h.2⟩

def Identifies (i : X ⥤ᵇ Y) (j : X ⥤ᵇ Z) : Prop :=
  ∃ (e : Y ⥤ᵇ Z), Nonempty (CategoryTheory.Functor.IsEquivalenceOver Y.p Z.p e.toFunctor) ∧
    ∃ (α : i.toFunctor ⋙ e.toFunctor ≅ j.toFunctor),
      ∀ x, Z.p.IsHomLift (𝟙 (X.p.obj x)) (α.hom.app x)

theorem presents_unique {i : X ⥤ᵇ Y} {j : X ⥤ᵇ Z} (hi : Presents J i)
    (hj : Presents J j) : Identifies i j := by
  have := hi.source.isFibered
  have := hi.target.isFibered
  have := hj.target.isFibered
  have h := hi.target.isFibredOneMorphism i.w
  have k := hj.target.isFibredOneMorphism j.w
  have hio := (covers_iff J i).mp hi.objects
  have hjo := (covers_iff J j).mp hj.objects
  have he := extend_isFibredOneMorphism h k hi.homs hj.stack.isMorSheaf hio
    hj.stack.hasEffectiveDescent
  exact ⟨⟨_,he.comp_eq⟩,nonempty_isEquivalenceOver_extend h J k hi.homs hio
      hj.homs hjo hi.stack hj.stack,
    Stackification.unit h k hi.homs hj.stack.isMorSheaf hio hj.stack.hasEffectiveDescent,
    isHomLift_unit_app h k hi.homs hj.stack.isMorSheaf hio hj.stack.hasEffectiveDescent⟩

end NcCubic.Paper.RelativeFibre.Descent
