/- The point quotient of a scheme groupoid. A compatible pair of
scheme points lifts to a point of the fibre product even when its two
residue fields differ. Hence one arrow suffices to witness equality. -/
module
public import NcCubic.StackQuotientSite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids Topology

variable {S : Scheme.{0}} (G : GroupoidScheme S)

theorem smooth_target (hs : Smooth G.source.left) : Smooth G.target.left := by
  have := groupoidInverse_left_isIso G
  rw [← G.source_inverse,Over.comp_left]
  infer_instance

def orbitSetoid : Setoid G.objects.left where
  r x y := ∃ z : G.arrows.left, G.source.left z = x ∧ G.target.left z = y
  iseqv := by
    constructor
    · intro x
      refine ⟨G.identity.left x,?_,?_⟩
      · rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.source_identity]
        rfl
      · rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.target_identity]
        rfl
    · rintro _ _ ⟨z,rfl,rfl⟩
      refine ⟨G.inverse.left z,?_,?_⟩
      · rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.source_inverse]
      · rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.target_inverse]
    · rintro x y z ⟨a,ha,hb⟩ ⟨b,hc,hd⟩
      have hpb : IsPullback (pullback.fst G.source G.target).left
          (pullback.snd G.source G.target).left G.source.left G.target.left :=
        (IsPullback.of_hasPullback G.source G.target).map (Over.forget S)
      obtain ⟨t,ht,hu⟩ := Scheme.exists_preimage_of_isPullback hpb b a (hc.trans hb.symm)
      refine ⟨G.comp.left t,?_,?_⟩
      · rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.source_comp,Over.comp_left,
          Scheme.Hom.comp_apply,hu,ha]
      · rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.target_comp,Over.comp_left,
          Scheme.Hom.comp_apply,ht,hd]

abbrev Orbit := Quotient (orbitSetoid G)
def proj : G.objects.left → Orbit G := Quotient.mk _

theorem proj_eq (x y : G.objects.left) :
    proj G x = proj G y ↔ ∃ z : G.arrows.left, G.source.left z = x ∧ G.target.left z = y :=
  Quotient.eq

theorem quotient_proj : IsQuotientMap (proj G) := isQuotientMap_quotient_mk'
theorem continuous_proj : Continuous (proj G) := (quotient_proj G).continuous
theorem surjective_proj : Function.Surjective (proj G) := (quotient_proj G).surjective

theorem saturation (U : Set G.objects.left) :
    proj G ⁻¹' (proj G '' U) = G.source.left '' (G.target.left ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨z,hz,rfl⟩ := (proj_eq G _ _).mp h.symm
    exact ⟨z,hy,hz⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,hz,((proj_eq G _ _).mpr ⟨z,rfl,rfl⟩).symm⟩

theorem open_proj (hs : Smooth G.source.left) : IsOpenMap (proj G) := by
  intro U hU
  rw [(quotient_proj G).isOpen_preimage.symm,saturation]
  exact G.source.left.isOpenMap _ (hU.preimage G.target.left.continuous)

end NcCubic.Paper.StackQuotient
