/- Dimension comparison for a finite type presentation over the
complex numbers, given a covering slice. -/
module
public import NcCubic.StackQuotientChartDimension
public import NcCubic.StackQuotientIntegerDimension
public import NcCubic.StackQuotientRelativePair
public import NcCubic.StackQuotientHomeo

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Dim
open AlgebraicGeometry CategoryTheory Stacks.Groupoids SchemeOrbit RelativeScheme
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Suitable.pointTopology
variable {C : BigFppfSite.{0}} {G : GroupoidScheme Base} (H : Suitable C G)

theorem dimension_locallyClosed (u : Slice.Cover H) (n : ℕ)
    (hs : SmoothOfRelativeDimension n G.source.left)
    (hc : FiniteBase G.objects ∧ FiniteBase G.arrows)
    {T : Set H.points} (ht : IsLocallyClosed T) :
    topologicalKrullDim (H.atlas ⁻¹' T) = topologicalKrullDim T + n := by
  obtain ⟨⟨h₁,h₂⟩,-,h₃⟩ := hc
  have : IsLocallyNoetherian G.objects.left := LocallyOfFiniteType.isLocallyNoetherian G.objects.hom
  have : CompactSpace G.objects.left := QuasiCompact.compactSpace_of_compactSpace G.objects.hom
  have : AlgebraicGeometry.IsNoetherian G.objects.left := ⟨⟩
  have : CompactSpace G.arrows.left := QuasiCompact.compactSpace_of_compactSpace G.arrows.hom
  exact dimension_of_cover_locallyClosed (H.atlas_chart (SmoothOfRelativeDimension.smooth n _))
    (quasiCompact_of_compactSpace _) n hs u ht

theorem dimension (u : Slice.Cover H) (n : ℕ)
    (hs : SmoothOfRelativeDimension n G.source.left)
    (hc : FiniteBase G.objects ∧ FiniteBase G.arrows)
    {T : Set H.points} (ht : IsClosed T) :
    topologicalKrullDim (H.atlas ⁻¹' T) = topologicalKrullDim T + n :=
  dimension_locallyClosed H u n hs hc ht.isLocallyClosed

theorem dimension_of_preimage_locallyClosed (u : Slice.Cover H) (n : ℕ)
    (hs : SmoothOfRelativeDimension n G.source.left)
    (hc : FiniteBase G.objects ∧ FiniteBase G.arrows)
    {T : Set H.points} (ht : IsLocallyClosed T) {m : ℕ}
    (hm : topologicalKrullDim (H.atlas ⁻¹' T) = (m : WithBot ℕ∞)) :
    ∃ d : ℕ, topologicalKrullDim T = (d : WithBot ℕ∞) ∧
      (d : ℤ) = (m : ℤ) - (n : ℤ) :=
  finite_sub ((dimension_locallyClosed H u n hs hc ht).symm.trans hm)

theorem dimension_of_preimage (u : Slice.Cover H) (n : ℕ)
    (hs : SmoothOfRelativeDimension n G.source.left)
    (hc : FiniteBase G.objects ∧ FiniteBase G.arrows)
    {T : Set H.points} (ht : IsClosed T) {m : ℕ}
    (hm : topologicalKrullDim (H.atlas ⁻¹' T) = (m : WithBot ℕ∞)) :
    ∃ d : ℕ, topologicalKrullDim T = (d : WithBot ℕ∞) ∧
      (d : ℤ) = (m : ℤ) - (n : ℤ) :=
  dimension_of_preimage_locallyClosed H u n hs hc ht.isLocallyClosed hm

end NcCubic.Paper.StackQuotient.Dim
