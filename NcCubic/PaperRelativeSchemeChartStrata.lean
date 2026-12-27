/- Any presentation chart for the stack of pairs has these intrinsic
locally closed strata, with saturated preimages and specified closures. -/
module
public import NcCubic.PaperRelativeSchemeStrata
public import NcCubic.StackQuotientRelative

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open StackQuotient Relative
variable {N : ℕ} [NeZero N] {Y : Type*} [TopologicalSpace Y] (hN : 0 < N)
  (q : (pairPresentation hN).objects.left → Y) (h : Chart (pairPresentation hN) q)
include h

theorem chart_stratum (h3 : 3 ≤ N) (i : Index N) :
    let f := q ∘ (space hN).symm
    let S := f '' piece i
    IsLocallyClosed S ∧ IsIrreducible S ∧ f ⁻¹' S = piece i ∧
    closure S = ((chart_atlas hN q h).classify h3 i).val := by
  let f := q ∘ (space hN).symm
  have he : f = h.homeo ∘ quotient hN := rfl
  refine ⟨?_,?_,?_,(chart_atlas hN q h).image_closure h3 i⟩
  · change IsLocallyClosed (f '' piece i)
    rw [he,Set.image_comp,rankPiece_image,Homeomorph.image_eq_preimage_symm]
    exact (rankPiece_locallyClosed hN i).preimage h.homeo.symm.continuous
  · change IsIrreducible (f '' piece i)
    rw [he,Set.image_comp,rankPiece_image]
    exact (rankPiece_irreducible hN h3 i).image _ h.homeo.continuous.continuousOn
  · change f ⁻¹' (f '' piece i) = _
    rw [he,Set.image_comp,Set.preimage_comp,Set.preimage_image_eq _ h.homeo.injective,
      rankPiece_image,rankPiece_preimage]

end NcCubic.Paper.RelativeScheme
