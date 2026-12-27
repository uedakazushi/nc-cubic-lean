/- The projected strata and their component dimensions for any
topological quotient chart of the projective action groupoid. -/
module
public import NcCubic.PaperRelativePGLOrbit
public import NcCubic.PaperRelativePGLComponentDimension
public import NcCubic.PaperRelativeSchemeChartStrata

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions
variable {N : ℕ} [NeZero N] {Y : Type*} [TopologicalSpace Y]

theorem Framing.pullChart {U V : Over Base}
    {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
    (D : Framing a p) (c : CoordinatesLaw D)
    {q : V.left → Y} (h : StackQuotient.Chart D.action.groupoid q) :
    StackQuotient.Chart a.groupoid (q ∘ p.left) := by
  have := D.smooth c
  have := SmoothOfRelativeDimension.smooth 1 p.left
  have := D.geometric c
  refine ⟨h.continuous.comp p.left.continuous,h.openMap.comp p.left.isOpenMap,
    h.onto.comp p.left.surjective,?_⟩
  intro x y
  exact (h.fibres_iff _ _).trans ((D.orbit_chart c).fibres x y)

variable (hN : 0 < N) (q : (Pairs N).left → Y)
  (h : StackQuotient.Chart (projectivePairAction hN).groupoid q)
include h

theorem chart_atlas : Atlas (q ∘ frameProjection hN) :=
  RelativeScheme.chart_atlas hN _ ((pairFraming hN).pullChart (pairCoordinates hN) h)

def classify (h3 : 3 ≤ N) : Index N ≃ irreducibleComponents Y :=
  (chart_atlas hN q h).classify h3

theorem classify_preimage (h3 : 3 ≤ N) (i : Index N) :
    q ⁻¹' (classify hN q h h3 i).val = (components hN h3 i).val := by
  apply (frame_atlas hN).surjective.preimage_injective
  exact ((chart_atlas hN q h).classify_preimage h3 i).trans
    ((frame_atlas hN).classify_preimage h3 i).symm

theorem chart_stratum (h3 : 3 ≤ N) (i : Index N) :
    let S := q '' rankPiece hN i
    IsLocallyClosed S ∧ IsIrreducible S ∧ q ⁻¹' S = rankPiece hN i ∧
    closure S = (classify hN q h h3 i).val := by
  have hs := RelativeScheme.chart_stratum hN _
    ((pairFraming hN).pullChart (pairCoordinates hN) h) h3 i
  dsimp only
  rw [← rankPiece_image,← Set.image_comp]
  refine ⟨hs.1,hs.2.1,?_,hs.2.2.2⟩
  apply (frame_atlas hN).surjective.preimage_injective
  rw [rankPiece_image hN,rankPiece_preimage hN]
  exact hs.2.2.1

theorem chart_components (h3 : 3 ≤ N) :
    ∃ e : Index N ≃ irreducibleComponents Y,
      (∀ i, (e i).val = closure (q '' rankPiece hN i) ∧
        q ⁻¹' (e i).val = (components hN h3 i).val ∧
        topologicalKrullDim (q ⁻¹' (e i).val) =
          (projectiveDimension N (count i) : WithBot ℕ∞) ∧
        (projectiveDimension N (count i) : ℤ) - ((N^2 - 1 : ℕ) : ℤ) =
          relativeDim N (count i)) ∧
      Nat.card (irreducibleComponents Y) = N / 3 ∧
      Nat.card (irreducibleComponents (q '' (frameProjection hN '' nonzero N))) = N / 3 := by
  have a := chart_atlas hN q h
  refine ⟨classify hN q h h3,?_,a.count_all h3,?_⟩
  · intro i
    refine ⟨(chart_stratum hN q h h3 i).2.2.2.symm,classify_preimage hN q h h3 i,
      ?_,dimension_formula h3 i⟩
    rw [classify_preimage hN q h,component_dimension]
  · rw [← Set.image_comp]
    exact a.count_nonzero h3

end NcCubic.Paper.RelativePGL
