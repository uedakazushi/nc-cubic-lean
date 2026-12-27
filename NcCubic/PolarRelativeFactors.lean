/- Local images are unchanged by passage to another object
presentation related by a vertical arrow in each direction. -/
module
public import NcCubic.PolarRelativeLocalImage

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false


variable {C : Type 1} [Category.{0} C] {A X Y Z : BasedCategory.{1,1} C}
    {J : GrothendieckTopology C} {i : X ⥤ᵇ Y} {j : Y ⥤ᵇ Z} {k : A ⥤ᵇ Z}

def Factors (k : A ⥤ᵇ Z) (j : Y ⥤ᵇ Z) : Prop :=
  ∀ a : A.obj, Image j (A.p.obj a) (k.obj a)

theorem LocalImage.of_factors {U : C} {z : Z.obj} (h : LocalImage J k U z)
    (hf : Factors k j) : LocalImage J j U z := by
  obtain ⟨R,hR,hl⟩ := h
  refine ⟨R,hR,?_⟩
  intro V f hu
  obtain ⟨a,m,hm⟩ := hl f hu
  obtain ⟨b,n,hn⟩ := hf a
  have he : A.p.obj a = V :=
    (Functor.congr_obj k.w a).symm.trans (IsHomLift.domain_eq Z.p f m)
  rw [he] at hn
  have h' : Z.p.IsHomLift (𝟙 V ≫ f) (n ≫ m) := inferInstance
  exact ⟨b,n ≫ m,by rwa [Category.id_comp] at h'⟩

theorem image_iff_local (hi : Presents J i)
    (hz : Z.p.IsFiberedInGroupoids) (ht : Z.p.IsStack J)
    (hf : j.toFunctor.Full) (hk : j.toFunctor.Faithful)
    (f₁ : Factors (i.comp j) k) (f₂ : Factors k j) {z : Z.obj} :
    Image j (Z.p.obj z) z ↔ LocalImage J k (Z.p.obj z) z :=
  ⟨fun h => (local_composite hi h).of_factors f₁,
    fun h => image_of_local hi.target hz hi.stack ht hf hk rfl (h.of_factors f₂)⟩

end NcCubic.Paper.RelativeFibre.Descent
