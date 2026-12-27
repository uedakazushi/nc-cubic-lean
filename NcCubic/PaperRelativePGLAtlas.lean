/- Irreducible components and support strata on the projective pair scheme.
The frame projection is an open quotient with irreducible fibres. -/
module
public import NcCubic.PaperRelativePGLFinite
public import NcCubic.PaperRelativePGLFibreRelation
public import NcCubic.PaperRelativeSchemeStrata

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative Topology
variable {N : ℕ} [NeZero N] (hN : 0 < N)

theorem frame_atlas : Atlas (frameProjection hN) := by
  have := pair_smooth_dimension hN
  have := SmoothOfRelativeDimension.smooth 1 (pairMap hN).left
  have := pair_geometric hN
  refine ⟨(pairMap hN).left.continuous.comp (space hN).symm.continuous,
    (pairMap hN).left.isOpenMap.comp (space hN).symm.isOpenMap,
    (pairMap hN).left.surjective.comp (space hN).symm.surjective,?_,nonzero_projection hN⟩
  intro y
  have h := (pairMap hN).left.isIrreducible_preimage (pairMap hN).left.isOpenMap
    (isIrreducible_singleton (x := y))
  have he : frameProjection hN ⁻¹' {y} = space hN '' ((pairMap hN).left ⁻¹' {y}) := by
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  rw [he]
  exact h.isPreirreducible.image _ (space hN).continuous.continuousOn

def components (h : 3 ≤ N) : Index N ≃ irreducibleComponents (Pairs N).left :=
  (frame_atlas hN).classify h
def puncturedComponents (h : 3 ≤ N) :
    Index N ≃ irreducibleComponents (frameProjection hN '' nonzero N) :=
  (frame_atlas hN).classify_nonzero h

def rankBound (hN : 0 < N) (d : ℕ) : Set (Pairs N).left :=
  frameProjection hN '' (Subtype.val ⁻¹' rankLE N d)

theorem rankBound_preimage (d : ℕ) :
    frameProjection hN ⁻¹' rankBound hN d = Subtype.val ⁻¹' rankLE N d := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y,hy,he⟩
  rw [← RelativeScheme.rankBound_preimage hN]
  exact ⟨y,hy,orbit_of_same_class hN he⟩

theorem rankBound_closed (d : ℕ) : IsClosed (rankBound hN d) := by
  rw [← isOpen_compl_iff,← Set.image_preimage_eq (rankBound hN d)ᶜ (frame_atlas hN).surjective]
  apply (frame_atlas hN).openMap
  rw [Set.preimage_compl,rankBound_preimage]
  exact ((rank_closed N d).preimage continuous_subtype_val).isOpen_compl

def rankPiece (hN : 0 < N) (i : Index N) : Set (Pairs N).left :=
  rankBound hN (3 * count i) \ rankBound hN (3 * count i - 1)

theorem rankPiece_preimage (i : Index N) : frameProjection hN ⁻¹' rankPiece hN i = piece i := by
  rw [rankPiece,Set.preimage_sdiff,rankBound_preimage,rankBound_preimage]
  ext x
  exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

theorem rankPiece_image (i : Index N) : frameProjection hN '' piece i = rankPiece hN i := by
  rw [← rankPiece_preimage hN,Set.image_preimage_eq _ (frame_atlas hN).surjective]

theorem rankPiece_locallyClosed (i : Index N) : IsLocallyClosed (rankPiece hN i) :=
  (rankBound_closed hN _).isLocallyClosed.inter ((rankBound_closed hN _).isOpen_compl.isLocallyClosed)

theorem rankPiece_closure (h : 3 ≤ N) (i : Index N) :
    closure (rankPiece hN i) = (components hN h i).val := by
  rw [← rankPiece_image]
  exact (frame_atlas hN).image_closure h i

theorem rankPiece_irreducible (h : 3 ≤ N) (i : Index N) : IsIrreducible (rankPiece hN i) := by
  rw [← isIrreducible_iff_closure,rankPiece_closure hN h]
  exact ((components hN h i).property).1

end NcCubic.Paper.RelativePGL
