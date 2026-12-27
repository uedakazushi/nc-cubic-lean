/- The image of a fully faithful morphism of stacks is local
for the topology. We express local membership by lifts from objects
in the image along every arrow in a covering sieve. -/
module
public import NcCubic.PolarRelativeUnique

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false


variable {C : Type 1} [Category.{0} C] {X Y Z : BasedCategory.{1,1} C}
    {J : GrothendieckTopology C} {i : X ⥤ᵇ Y} {j : Y ⥤ᵇ Z}

def Image (j : Y ⥤ᵇ Z) (U : C) (z : Z.obj) : Prop :=
  ∃ (y : Y.obj) (m : j.obj y ⟶ z), Z.p.IsHomLift (𝟙 U) m

def LocalImage (J : GrothendieckTopology C) (j : Y ⥤ᵇ Z) (U : C) (z : Z.obj) : Prop :=
  ∃ R ∈ J U, ∀ ⦃V⦄ (f : V ⟶ U), R f →
    ∃ (y : Y.obj) (m : j.obj y ⟶ z), Z.p.IsHomLift f m

theorem image_of_local (hy : Y.p.IsFiberedInGroupoids) (hz : Z.p.IsFiberedInGroupoids)
    (hs : Y.p.IsStack J) (ht : Z.p.IsStack J)
    (hf : j.toFunctor.Full) (hk : j.toFunctor.Faithful)
    {U : C} {z : Z.obj} (he : Z.p.obj z = U) (h : LocalImage J j U z) :
    Image j U z := by
  have := hy.isFibered
  have := hz.isFibered
  obtain ⟨R,hR,hl⟩ := h
  have H := hz.isFibredOneMorphism j.w
  have h₁ := exists_iso_of_locally_essImage H hs.hasEffectiveDescent
    (ht.isMorSheaf U) (Fiber.mk he) hR
  obtain ⟨x,⟨e⟩⟩ := h₁ (by
    intro V f hu
    obtain ⟨y,m,hm⟩ := hl f hu
    have hy : Y.p.obj y = V :=
      (Functor.congr_obj j.w y).symm.trans (IsHomLift.domain_eq Z.p f m)
    have := hz.isStronglyCartesian_homLift f m
    refine ⟨Fiber.mk hy,⟨?_⟩⟩
    exact fiberIsoOfCartesian f m (IsPreFibered.pullbackMap he f) inferInstance inferInstance)
  exact ⟨x.val,Fiber.fiberInclusion.map e.hom,inferInstance⟩

theorem local_composite (hi : Presents J i) {U : C} {z : Z.obj}
    (h : Image j U z) : LocalImage J (i.comp j) U z := by
  obtain ⟨y,m,hm⟩ := h
  have he : Y.p.obj y = U :=
    (Functor.congr_obj j.w y).symm.trans (IsHomLift.domain_eq Z.p (𝟙 U) m)
  subst U
  obtain ⟨R,hR,hl⟩ := hi.objects y
  refine ⟨R,hR,?_⟩
  intro V f hf
  obtain ⟨x,u,hu⟩ := hl f hf
  have := isHomLift_map_of_comp_eq j.w f u
  have h' : Z.p.IsHomLift (f ≫ 𝟙 _) (j.map u ≫ m) := inferInstance
  exact ⟨x,j.map u ≫ m,by rwa [Category.comp_id] at h'⟩

end NcCubic.Paper.RelativeFibre.Descent
