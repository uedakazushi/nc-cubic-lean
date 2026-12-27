/- Dimension of the inverse image of a locally closed subset under the
quotient atlas. The two sides are computed on the common scheme D.
This proves the formula for the actual topological Krull dimension. -/
module
public import NcCubic.StackQuotientSliceStalk
public import NcCubic.StackQuotientSliceNoetherian
public import NcCubic.StackQuotientSmoothDimension
public import NcCubic.StackQuotientSliceSite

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
open TopologicalSpace

theorem chart_dimension_locallyClosed [AlgebraicGeometry.IsNoetherian G.objects.left]
    (hc : QuasiCompact G.source.left) (n : ℕ) (hs : SmoothOfRelativeDimension n G.source.left)
    (hf : Etale (a ≫ G.target).left) (he : Surjective (a ≫ G.target).left)
    {T : Set Y} (ht : IsLocallyClosed T) :
    topologicalKrullDim (q ⁻¹' T) = topologicalKrullDim T + n := by
  have : QuasiSober Y := quasiSober_of_noetherianSpace_surjective hq.continuous hq.onto
  have : IsLocallyNoetherian Z.left := slice_noetherian h hf
  have hp : IsPullback a.left b.left G.source.left i.left := h.map (Over.forget S)
  have : SmoothOfRelativeDimension n b.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) hp hs
  have := slice_surjective h
  have eq : (a ≫ G.target).left ⁻¹' (q ⁻¹' T) = b.left ⁻¹' ((q ∘ i.left) ⁻¹' T) := by
    ext d
    change q ((a ≫ G.target).left d) ∈ T ↔ q (i.left (b.left d)) ∈ T
    rw [relate h hq d]
  have hzero := smooth_preimage_locallyClosed 0 (a ≫ G.target).left (ht.preimage hq.continuous)
  rw [Nat.cast_zero,add_zero,eq] at hzero
  rw [← hzero,smooth_preimage_locallyClosed n b.left (ht.preimage (hq.continuous.comp i.left.continuous)),
    slice_dim_locallyClosed h hq hc hf he ht]

theorem chart_dimension [AlgebraicGeometry.IsNoetherian G.objects.left]
    (hc : QuasiCompact G.source.left) (n : ℕ) (hs : SmoothOfRelativeDimension n G.source.left)
    (hf : Etale (a ≫ G.target).left) (he : Surjective (a ≫ G.target).left)
    {T : Set Y} (ht : IsClosed T) :
    topologicalKrullDim (q ⁻¹' T) = topologicalKrullDim T + n :=
  chart_dimension_locallyClosed h hq hc n hs hf he ht.isLocallyClosed

omit h in
theorem dimension_of_cover_locallyClosed [AlgebraicGeometry.IsNoetherian G.objects.left]
    (hc : QuasiCompact G.source.left) (n : ℕ) (hs : SmoothOfRelativeDimension n G.source.left)
    {C : BigFppfSite.{0}} {H : Suitable C G} (u : Slice.Cover H)
    {T : Set Y} (ht : IsLocallyClosed T) :
    topologicalKrullDim (q ⁻¹' T) = topologicalKrullDim T + n := by
  apply chart_dimension_locallyClosed (Slice.over_square H u.cartesian) hq hc n hs
  · have hx := u.etale
    rw [Functor.map_comp] at hx
    exact hx
  · have hx := u.surjective
    rw [Functor.map_comp] at hx
    exact hx
  · exact ht

omit h in
theorem dimension_of_cover [AlgebraicGeometry.IsNoetherian G.objects.left]
    (hc : QuasiCompact G.source.left) (n : ℕ) (hs : SmoothOfRelativeDimension n G.source.left)
    {C : BigFppfSite.{0}} {H : Suitable C G} (u : Slice.Cover H)
    {T : Set Y} (ht : IsClosed T) :
    topologicalKrullDim (q ⁻¹' T) = topologicalKrullDim T + n :=
  dimension_of_cover_locallyClosed hq hc n hs u ht.isLocallyClosed

end NcCubic.Paper.StackQuotient.Dim
