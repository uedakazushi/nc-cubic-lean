/- The map on points induced by a slice. Saturation and each
point fibre can be computed before taking the quotient. -/
module
public import NcCubic.StackQuotientChart
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Dim
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
    {D Z : Over S} {a : D ⟶ G.arrows} {b : D ⟶ Z} {i : Z ⟶ G.objects}
    (h : IsPullback a b G.source i)
    {Y : Type*} [TopologicalSpace Y] {q : G.objects.left → Y} (hq : Chart G q)
include h hq

theorem relate (d : D.left) : q (i.left (b.left d)) = q ((a ≫ G.target).left d) := by
  refine (hq.fibres _ _).mpr ⟨a.left d,?_,rfl⟩
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← Over.comp_left,
    ← Over.comp_left,h.w]

theorem slice_fibres (z : Z.left) (x : G.objects.left) :
    q (i.left z) = q x ↔ ∃ d : D.left, b.left d = z ∧ (a ≫ G.target).left d = x := by
  constructor
  · intro he
    obtain ⟨r,hr,ht⟩ := (hq.fibres _ _).mp he
    have hp : IsPullback a.left b.left G.source.left i.left := h.map (Over.forget S)
    obtain ⟨d,hd,hb⟩ := Scheme.exists_preimage_of_isPullback hp r z hr
    exact ⟨d,hb,by rw [Over.comp_left,Scheme.Hom.comp_apply,hd,ht]⟩
  · rintro ⟨d,rfl,rfl⟩
    exact relate h hq d

theorem slice_saturation (W : Set Z.left) :
    q ⁻¹' ((q ∘ i.left) '' W) = (a ≫ G.target).left '' (b.left ⁻¹' W) := by
  ext x
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨d,rfl,hx⟩ := (slice_fibres h hq z x).mp he
    exact ⟨d,hz,hx⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨_,hd,relate h hq d⟩

theorem open_slice (hf : Etale (a ≫ G.target).left) : IsOpenMap (q ∘ i.left) := by
  intro W hW
  rw [hq.quotient.isOpen_preimage.symm,slice_saturation h hq]
  exact (a ≫ G.target).left.isOpenMap _ (hW.preimage b.left.continuous)

theorem onto_slice (hf : Surjective (a ≫ G.target).left) :
    Function.Surjective (q ∘ i.left) := by
  intro y
  obtain ⟨x,rfl⟩ := hq.onto y
  obtain ⟨d,rfl⟩ := (a ≫ G.target).left.surjective x
  exact ⟨_,relate h hq d⟩

end NcCubic.Paper.StackQuotient.Dim
