/- Exactness, uniqueness and connected centres. -/
module
public import NcCubic.LiftingClass

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry
attribute [local instance] secAlg
set_option maxHeartbeats 600000

variable {n d q : ℕ} {I : (P n).IdealSheafData} {F : A0 n d}
    (hn : F ≠ 0) (hi : Inside I F)

def restrict (q : ℕ) : ambientSections I (q+1) d →ₗ[ℂ] onSections I F (q+1) :=
  (restriction F).restrict (p := ambientSections I (q+1) d) (q := onSections I F (q+1))
    (fun _ h => ((solution_zero hi).mpr h).along hn)

variable [Smooth (projection I)] [Smooth (projection (Xeq F))] [Nonempty I.subscheme]
    (hd : Positive I) (hq : 1 ≤ q)

include hq in
omit [Smooth (projection I)] in
theorem restrict_injective : Function.Injective (restrict hn hi q) :=
  fun _ _ h => Subtype.ext (restricts_injective hn hi hq (Subtype.property _) (Subtype.property _)
    (congrArg Subtype.val h))

theorem exact_lift (s : onSections I F (q+1)) :
    delta hd hq hn hi s = 0 ↔ s ∈ Set.range (restrict hn hi q) := by
  constructor
  · intro hz
    obtain ⟨h,t,he,hs⟩ := solution_of_section hd hn hi s
    change liftClass hd hq hn hi s = 0 at hz
    rw [liftClass_eq hd hq hn hi s he hs,offset_zero] at hz
    obtain ⟨c,hc⟩ := hz
    refine ⟨⟨h-c • F,hs.subtract c hc hi⟩,Subtype.ext ?_⟩
    change restriction F (h-c • F) = s.val
    rw [map_sub,(restriction_zero F hn _).mpr ⟨c,rfl⟩,sub_zero,he]
  · rintro ⟨h,rfl⟩
    have hs : Solution I F q h.val 0 := (solution_zero hi).mpr h.property
    exact (liftClass_eq hd hq hn hi _ rfl hs).trans (map_zero _)

theorem exact_sections : Function.Exact (restrict hn hi q) (delta hd hq hn hi) :=
  exact_lift hn hi hd hq

theorem existsUnique_lift (s : onSections I F (q+1)) :
    delta hd hq hn hi s = 0 ↔
      ∃! h : ambientSections I (q+1) d, restrict hn hi q h = s := by
  rw [exact_lift hn hi hd hq]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,rfl,fun _ e => restrict_injective hn hi hq e⟩
  · exact fun h => h.exists

include hd hq in
theorem connected_lift [ConnectedSpace I.subscheme] :
    Function.Bijective (restrict hn hi q) := by
  refine ⟨restrict_injective hn hi hq,fun s => (exact_lift hn hi hd hq s).mp ?_⟩
  obtain ⟨h,t,he,hs⟩ := solution_of_section hd hn hi s
  exact (liftClass_eq hd hq hn hi s he hs).trans (zero_class_of_connected I _)

end NcCubic.Paper.Lifting
