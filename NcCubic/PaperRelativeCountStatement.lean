/- A-v66, Theorem pg-fermat-relative-count (3). The projective
presentation is used for the component space and its dimension.
The two reduced quotient strata are compared over this same space. -/
module
public import NcCubic.PaperStackRelativeStratumDimension
public import NcCubic.PaperStackRelativeRanks
public import NcCubic.PaperRelativePGLReducedQuotients

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient Relative RelativePGL
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace RelativePGL.Supports
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

/-- All component closures, as a bijection indexed by k = i+1.
The dense open subset is identified with the stratum on the atlas.
Its Krull dimension and that of the closure have the same formula. -/
def ComponentData (h3 : 3 ≤ N) : Prop :=
  ∃ e : Index N ≃ irreducibleComponents s.pair.points,
    ∀ i, (e i).val = (s.stackComponents h3 i).val ∧
      IsLocallyClosed (s.stackStratum i) ∧ IsIrreducible (s.stackStratum i) ∧
      s.pair.atlas ⁻¹' s.stackStratum i = rankPiece hN i ∧
      closure (s.stackStratum i) = (e i).val ∧
      IsOpen ((Subtype.val : (e i).val → _) ⁻¹' s.stackStratum i) ∧
      Dense ((Subtype.val : (e i).val → _) ⁻¹' s.stackStratum i) ∧
      (∀ j, closure (s.stackStratum i) ⊆ closure (s.stackStratum j) ↔ i = j) ∧
      s.Dimensions h3 i

theorem components_of_cover (u : Slice.Cover s.pair) (h3 : 3 ≤ N) :
    s.ComponentData h3 := by
  refine ⟨s.stackComponents h3,fun i => ?_⟩
  obtain ⟨hl,hi,hp,he⟩ := s.stratum h3 i
  obtain ⟨ho,hd⟩ := s.dense_open h3 i
  exact ⟨rfl,hl,hi,hp,he,ho,hd,s.inclusion_iff h3 i,s.dimensions_of_cover u h3 i⟩

/-- Removing the zero section restricts each component and leaves
the number of components unchanged. -/
def PuncturedData (h3 : 3 ≤ N) : Prop :=
  IsOpen s.punctured ∧ s.pair.atlas ⁻¹' s.punctured = frameProjection hN '' nonzero N ∧
  (∀ i, s.stackStratum i ⊆ s.punctured) ∧
  (∃ e : Index N ≃ irreducibleComponents s.punctured,
    ∀ i, (e i).val = Subtype.val ⁻¹' (s.stackComponents h3 i).val) ∧
  Nat.card (irreducibleComponents s.pair.points) = N / 3 ∧
  Nat.card (irreducibleComponents s.punctured) = N / 3

theorem punctured_data (h3 : 3 ≤ N) : s.PuncturedData h3 :=
  ⟨s.open_punctured,s.atlas_punctured,s.stratum_nonzero,
    ⟨s.stackPuncturedComponents h3,s.restriction h3⟩,s.cardinalities h3⟩

end RelativePGL.Supports

def RelativeCountStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    let hN := Nat.succ_pos (n+1)
    let h3 : 3 ≤ n+2 := by omega
    (∃ C : BigFppfSite.{0}, Supports C hN ∧ Suitable C (RelativeScheme.pairPresentation hN)) ∧
    ∀ (C : BigFppfSite.{0}) (s : Supports C hN),
      s.Ranks (by omega) ∧ s.ComponentData h3 ∧ s.PuncturedData h3 ∧
      ∀ (u : Suitable C (RelativeScheme.pairPresentation hN)) (i : Relative.Index (n+2)),
        Stratum.Quotients s u i h3

theorem relativeCount_of_covers
    (hc : ∀ (n : ℕ), 3 ≤ n → ∀ (C : BigFppfSite.{0}) (s : Supports C (Nat.succ_pos (n+1))),
      Nonempty (Slice.Cover s.pair)) : RelativeCountStatement := by
  intro n hn hN h3
  obtain ⟨C,t,s,-⟩ := exists_common hN ∅
  refine ⟨⟨C,s,t.pair⟩,?_⟩
  intro B b
  obtain ⟨u⟩ := hc n hn B b
  exact ⟨b.ranks (by omega),b.components_of_cover u h3,b.punctured_data h3,
    fun v i => Stratum.quotients b v i h3⟩

end NcCubic.Paper
