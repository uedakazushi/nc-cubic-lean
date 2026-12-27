/- The locally closed rank strata descend to the actual quotient
space, and each has one of its irreducible components as closure. -/
module
public import NcCubic.PaperRelativeSchemeRank

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open Relative Topology
variable {N : ℕ} [NeZero N] (hN : 0 < N)

def rankBound (hN : 0 < N) (d : ℕ) : Set (PairOrbit hN) :=
  quotient hN '' (Subtype.val ⁻¹' rankLE N d)

theorem rankBound_preimage (d : ℕ) :
    quotient hN ⁻¹' rankBound hN d = Subtype.val ⁻¹' rankLE N d := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y,hy,he⟩
  obtain ⟨z,hz,hw⟩ := (quotient_eq hN y x).mp he
  have hs : (pairPresentation hN).source.left z ∈ bounded hN d := by
    rw [hz]
    change (space hN ((space hN).symm y)).val ∈ rankLE N d
    rw [Homeomorph.apply_symm_apply]
    exact hy
  have ht := bounded_arrows hN d z hs
  rw [hw] at ht
  change (space hN ((space hN).symm x)).val ∈ rankLE N d at ht
  rw [Homeomorph.apply_symm_apply] at ht
  exact ht

theorem rankBound_closed (d : ℕ) : IsClosed (rankBound hN d) := by
  rw [← isOpen_compl_iff,← Set.image_preimage_eq (rankBound hN d)ᶜ (atlas hN).surjective]
  apply (atlas hN).openMap
  rw [Set.preimage_compl,rankBound_preimage]
  exact ((rank_closed N d).preimage continuous_subtype_val).isOpen_compl

def rankPiece (hN : 0 < N) (i : Index N) : Set (PairOrbit hN) :=
  rankBound hN (3 * count i) \ rankBound hN (3 * count i - 1)

theorem rankPiece_preimage (i : Index N) : quotient hN ⁻¹' rankPiece hN i = piece i := by
  rw [rankPiece,Set.preimage_sdiff,rankBound_preimage,rankBound_preimage]
  ext x
  exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

theorem rankPiece_image (i : Index N) : quotient hN '' piece i = rankPiece hN i := by
  rw [← rankPiece_preimage hN,Set.image_preimage_eq _ (atlas hN).surjective]

theorem rankPiece_locallyClosed (i : Index N) : IsLocallyClosed (rankPiece hN i) :=
  (rankBound_closed hN _).isLocallyClosed.inter ((rankBound_closed hN _).isOpen_compl.isLocallyClosed)

theorem rankPiece_closure (h : 3 ≤ N) (i : Index N) :
    closure (rankPiece hN i) = (classify hN h i).val := by
  rw [← rankPiece_image]
  exact (atlas hN).image_closure h i

theorem rankPiece_irreducible (h : 3 ≤ N) (i : Index N) : IsIrreducible (rankPiece hN i) := by
  rw [← isIrreducible_iff_closure,rankPiece_closure hN h]
  exact ((classify hN h i).property).1

end NcCubic.Paper.RelativeScheme
