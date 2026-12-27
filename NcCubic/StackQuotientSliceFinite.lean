/- Over a compact open of a slice, the space of outgoing arrows
is quasi-compact. Étaleness of the target map gives finite fibres
there, so the slice-to-quotient map has locally finite fibres. -/
module
public import NcCubic.StackQuotientFiniteFibre
public import NcCubic.StackQuotientSlicePoints
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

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

theorem slice_finite [QuasiSeparatedSpace G.objects.left]
    (hs : QuasiCompact G.source.left) (hf : Etale (a ≫ G.target).left) :
    LocallyFiniteFibres (q ∘ i.left) := by
  intro z
  obtain ⟨W,hW,hz,-⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) (by simp)
  refine ⟨W,W.2,hz,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq.onto y
  have hp : IsPullback a.left b.left G.source.left i.left := h.map (Over.forget S)
  have : QuasiCompact b.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hp hs
  let V : D.left.Opens := b.left ⁻¹ᵁ W
  have : CompactSpace V := isCompact_iff_compactSpace.mp (b.left.isCompact_preimage hW.isCompact)
  let f := V.ι ≫ (a ≫ G.target).left
  have : Etale f := by unfold f; infer_instance
  have := (locallyQuasiFinite_of_etale f).2
  apply ((f.finite_preimage_singleton x).image (V.ι ≫ b.left)).subset
  rintro w ⟨hw,e⟩
  obtain ⟨d,rfl,hd⟩ := (slice_fibres h hq w x).mp e
  exact ⟨⟨d,hw⟩,hd,rfl⟩

end NcCubic.Paper.StackQuotient.Dim
