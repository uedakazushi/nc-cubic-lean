/- The pair presentation determines the components of any of its
open quotient charts, with a specified inverse image for each closure. -/
module
public import NcCubic.StackQuotientChart
public import NcCubic.PaperRelativeSchemeAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry StackQuotient Relative
variable {N : ℕ} [NeZero N] {Y : Type*} [TopologicalSpace Y]
  (hN : 0 < N) (q : (pairPresentation hN).objects.left → Y)
  (h : Chart (pairPresentation hN) q)
include h

theorem chart_atlas : Atlas (q ∘ (space hN).symm) := by
  have e : (q ∘ (space hN).symm) = h.homeo ∘ quotient hN := rfl
  rw [e]
  have a := atlas hN
  refine ⟨h.homeo.continuous.comp a.continuous, h.homeo.isOpenMap.comp a.openMap,
    h.homeo.surjective.comp a.surjective, ?_, ?_⟩
  · intro y
    have he : h.homeo ⁻¹' {y} = {h.homeo.symm y} := by
      ext z
      exact h.homeo.toEquiv.eq_symm_apply.symm
    rw [Set.preimage_comp,he]
    exact a.fibres _
  · rw [Set.image_comp, Set.preimage_comp, Set.preimage_image_eq _ h.homeo.injective]
    exact a.zero

theorem chart_components (h3 : 3 ≤ N) :
    let f := q ∘ (space hN).symm
    ∃ e : Index N ≃ irreducibleComponents Y,
      (∀ i, (e i).val = closure (f '' piece i) ∧ f ⁻¹' (e i).val = component i ∧
        topologicalKrullDim (f ⁻¹' (e i).val) =
          (pairDimension N (count i) : WithBot ℕ∞)) ∧
      Nat.card (irreducibleComponents Y) = N / 3 ∧
      Nat.card (irreducibleComponents (f '' nonzero N)) = N / 3 := by
  have a := chart_atlas hN q h
  exact ⟨a.classify h3, fun i => ⟨(a.image_closure h3 i).symm, a.classify_preimage h3 i,
    a.dimension_preimage h3 i⟩, a.count_all h3, a.count_nonzero h3⟩

end NcCubic.Paper.RelativeScheme
