/- Topological part of the dimension calculation for an étale slice.
Only local finiteness of fibres on the source is needed, since the
slice itself may be a coproduct of many local slices. -/
module
public import StacksFrontier.Topology.Dimension.OpenGeneralizingMap
public import StacksFrontier.Topology.Sober.NoetherianSurjection
public import Mathlib.Topology.LocalAtTarget
public import StacksFrontier.Topology.Sober.LocallyClosed

@[expose] public section
namespace NcCubic.Paper.StackQuotient.Dim
open Topology TopologicalSpace
set_option maxHeartbeats 350000
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem specializes_of_finite {T : Set X} (h : T.Finite) {x : X}
    (hx : x ∈ closure T) : ∃ t ∈ T, t ⤳ x := by
  induction T, h using Set.Finite.induction_on with
  | empty => simp at hx
  | @insert a s ha hs ih =>
    rw [← Set.singleton_union, closure_union] at hx
    rcases hx with h|h
    · exact ⟨a,Set.mem_insert _ _,specializes_iff_mem_closure.mpr h⟩
    · obtain ⟨b,hb,h⟩ := ih h
      exact ⟨b,Set.mem_insert_of_mem _ hb,h⟩

def LocallyFiniteFibres (f : X → Y) : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y : Y, (W ∩ f ⁻¹' {y}).Finite

theorem lift_specializations {f : X → Y} (h : IsOpenMap f) (hf : LocallyFiniteFibres f) :
    GeneralizingMap f := by
  intro x y hy
  obtain ⟨W,ho,hx,hw⟩ := hf x
  have hcl : x ∈ closure (W ∩ f ⁻¹' {y}) := by
    refine mem_closure_iff.mpr ?_
    intro V hV hxV
    have : y ∈ f '' (V ∩ W) :=
      hy.mem_open (h _ (hV.inter ho)) ⟨x,⟨hxV,hx⟩,rfl⟩
    obtain ⟨z,hz,e⟩ := this
    exact ⟨z,hz.1,hz.2,e⟩
  obtain ⟨t,ht,hs⟩ := specializes_of_finite (hw y) hcl
  exact ⟨t,hs,ht.2⟩

theorem t0 [T0Space X] {f : X → Y} (hs : Function.Surjective f)
    (hg : GeneralizingMap f) (hi : ∀ ⦃a b : X⦄, a ⤳ b → f a = f b → a = b) :
    T0Space Y := by
  refine (t0Space_iff_inseparable Y).mpr ?_
  intro y z hyz
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨b,hb,rfl⟩ := hg hyz.specializes'
  obtain ⟨a,ha,he⟩ := hg hyz.specializes
  have hax := hi (ha.trans hb) he
  subst a
  exact congrArg f (inseparable_iff_eq.mp (ha.antisymm hb))

theorem dim_preimage_locallyClosed [T0Space X] [QuasiSober X] [QuasiSober Y] {f : X → Y}
    (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f)
    (hf : LocallyFiniteFibres f) (hi : ∀ ⦃a b : X⦄, a ⤳ b → f a = f b → a = b)
    {T : Set Y} (ht : IsLocallyClosed T) :
    topologicalKrullDim (f ⁻¹' T) = topologicalKrullDim T := by
  have hg := lift_specializations ho hf
  have : T0Space Y := t0 hs hg hi
  have : QuasiSober T := ht.quasiSober
  have : QuasiSober (f ⁻¹' T) := (ht.preimage hc).quasiSober
  have hct : Continuous (T.restrictPreimage f) := hc.restrictPreimage
  refine le_antisymm (topologicalKrullDim_le_of_injOn_specializes
    (T.restrictPreimage f) hct ?_) (topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      _ hct ?_ (Or.inr (hg.restrictPreimage T)))
  · intro a b hab heq
    exact Subtype.ext (hi ((subtype_specializes_iff _ _).mp hab) (congrArg Subtype.val heq))
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨⟨x,hy⟩,rfl⟩

theorem dim_preimage [T0Space X] [QuasiSober X] [QuasiSober Y] {f : X → Y}
    (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f)
    (hf : LocallyFiniteFibres f) (hi : ∀ ⦃a b : X⦄, a ⤳ b → f a = f b → a = b)
    {T : Set Y} (ht : IsClosed T) :
    topologicalKrullDim (f ⁻¹' T) = topologicalKrullDim T :=
  dim_preimage_locallyClosed hc ho hs hf hi ht.isLocallyClosed

end NcCubic.Paper.StackQuotient.Dim
