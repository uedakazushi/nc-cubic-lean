/- A stackification map with an already stack-valued source is
an equivalence over the base. This also applies to a sheaf regarded
as a stack with discrete fibres. -/
module
public import NcCubic.PolarRelativeUnique

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor.Stackification

variable {C : Type 1} [Category.{0} C] {X Y : BasedCategory.{1,1} C}
    {J : GrothendieckTopology C} {i : X ⥤ᵇ Y}

theorem presents_of_equiv (hx : X.p.IsFiberedInGroupoids) (hy : Y.p.IsFiberedInGroupoids)
    (hs : Y.p.IsStack J) (he : CategoryTheory.Functor.IsEquivalenceOver X.p Y.p i.toFunctor) :
    Presents J i := by
  have := hx.isFibered
  have := hy.isFibered
  refine ⟨hx,hy,hs,?_,(covers_iff J i).mpr ?_⟩
  · intro U x y
    have h := bijective_morPresheafMap_app_of_isEquivalenceOver
      (hy.isFibredOneMorphism i.w) he x y
    exact ⟨Presheaf.isLocallyInjective_of_injective _ _ (fun g => (h g).1),
      Presheaf.isLocallySurjective_of_surjective _ _ (fun g => (h g).2)⟩
  · intro U y
    refine ⟨⊤,J.top_mem _,fun V u _ => ?_⟩
    have := essSurj_fiberFunctorOfCompEq_of_isEquivalenceOver i.w he V
    exact ⟨_,⟨(fiberFunctorOfCompEq i.w V).objObjPreimageIso _⟩⟩

theorem presents_identity (hx : X.p.IsFiberedInGroupoids) (hs : X.p.IsStack J) :
    Presents J (BasedFunctor.id X) :=
  presents_of_equiv hx hx hs
    ⟨𝟭 _,rfl,Iso.refl _,Iso.refl _,fun _ => IsHomLift.id rfl,fun _ => IsHomLift.id rfl⟩

theorem equiv_of_presents (hi : Presents J i) (hs : X.p.IsStack J) :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver X.p Y.p i.toFunctor) := by
  have := hi.source.isFibered
  have := hi.target.isFibered
  have hid := presents_identity hi.source hs
  exact nonempty_isEquivalenceOver_of_locally_fullyFaithful
    (hi.source.isFibredOneMorphism (BasedFunctor.id X).w) (hi.target.isFibredOneMorphism i.w) J
    hid.homs ((covers_iff J _).mp hid.objects)
    hi.homs ((covers_iff J _).mp hi.objects) hs hi.stack

end NcCubic.Paper.RelativeFibre.Descent
