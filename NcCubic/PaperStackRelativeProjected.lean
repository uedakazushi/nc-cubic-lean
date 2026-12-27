/- The strata, component closures and punctured components on
the quotient by the projective linear group. -/
module
public import NcCubic.PaperStackRelativeDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Supports
open AlgebraicGeometry StackQuotient Relative
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

def project : total N → s.pair.points := s.pair.atlas ∘ frameProjection hN

theorem projectAtlas : Atlas s.project :=
  chart_atlas hN _ (s.pair.atlas_chart (source_smooth hN (projectivePairAction hN)))

def stackStratum (i : Index N) : Set s.pair.points := s.pair.atlas '' rankPiece hN i

def punctured : Set s.pair.points := s.project '' nonzero N

theorem open_punctured : IsOpen s.punctured :=
  s.projectAtlas.openMap _ (nonzero_open N)

theorem preimage_punctured : s.project ⁻¹' s.punctured = nonzero N :=
  s.projectAtlas.zero

theorem atlas_punctured :
    s.pair.atlas ⁻¹' s.punctured = frameProjection hN '' nonzero N := by
  apply (frame_atlas hN).surjective.preimage_injective
  exact s.preimage_punctured.trans (frame_atlas hN).zero.symm

def stackPuncturedComponents (h3 : 3 ≤ N) :
    Index N ≃ irreducibleComponents s.punctured :=
  s.projectAtlas.classify_nonzero h3

theorem restriction (h3 : 3 ≤ N) (i : Index N) :
    (s.stackPuncturedComponents h3 i).val =
      Subtype.val ⁻¹' (s.stackComponents h3 i).val := rfl

theorem cardinalities (h3 : 3 ≤ N) :
    Nat.card (irreducibleComponents s.pair.points) = N / 3 ∧
    Nat.card (irreducibleComponents s.punctured) = N / 3 :=
  ⟨s.projectAtlas.count_all h3, s.projectAtlas.count_nonzero h3⟩

theorem stratum (h3 : 3 ≤ N) (i : Index N) :
    IsLocallyClosed (s.stackStratum i) ∧ IsIrreducible (s.stackStratum i) ∧
    s.pair.atlas ⁻¹' s.stackStratum i = rankPiece hN i ∧
    closure (s.stackStratum i) = (s.stackComponents h3 i).val :=
  chart_stratum hN s.pair.atlas
    (s.pair.atlas_chart (source_smooth hN (projectivePairAction hN))) h3 i

theorem project_preimage (h3 : 3 ≤ N) (i : Index N) :
    s.project ⁻¹' s.stackStratum i = piece i := by
  rw [project,Set.preimage_comp,(s.stratum h3 i).2.2.1,rankPiece_preimage]

theorem project_image (i : Index N) :
    s.project '' piece i = s.stackStratum i := by
  rw [project,Set.image_comp,rankPiece_image]
  rfl

theorem stratum_nonzero (i : Index N) : s.stackStratum i ⊆ s.punctured := by
  rw [← s.project_image]
  exact Set.image_mono (piece_nonzero i)

theorem component_preimage (h3 : 3 ≤ N) (i : Index N) :
    s.pair.atlas ⁻¹' (s.stackComponents h3 i).val = (components hN h3 i).val :=
  classify_preimage hN s.pair.atlas
    (s.pair.atlas_chart (source_smooth hN (projectivePairAction hN))) h3 i

end NcCubic.Paper.RelativePGL.Supports
