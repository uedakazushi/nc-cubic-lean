/- On the quotient by the projective linear group the reduced
rank stratum itself has the dimension of its closure. -/
module
public import NcCubic.PaperStackRelativeGeneric
public import NcCubic.PaperRelativePGLReducedStratum
public import NcCubic.PaperStackRelativeFormula

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Supports
open AlgebraicGeometry StackQuotient Relative
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)
open FermatDimensions

theorem atlas_stratum_dimension (h3 : 3 ≤ N) (i : Index N) :
    topologicalKrullDim (s.pair.atlas ⁻¹' s.stackStratum i) =
      (projectiveDimension N (count i) : WithBot ℕ∞) := by
  rw [(s.stratum h3 i).2.2.1, ← Stratum.projective_range hN i]
  let e := (Stratum.inclusion hN i).left.isEmbedding.toHomeomorph
  rw [← e.isHomeomorph.topologicalKrullDim_eq, Stratum.projective_dimension hN i h3]

theorem stratum_of_cover (u : Slice.Cover s.pair) (h3 : 3 ≤ N) (i : Index N) :
    ∃ d : ℕ, topologicalKrullDim (s.stackStratum i) = (d : WithBot ℕ∞) ∧
      (d : ℤ) = relativeDim N (count i) := by
  obtain ⟨d,hd,he⟩ := Dim.dimension_of_preimage_locallyClosed s.pair u (N^2-1)
    (source_dimension hN (projectivePairAction hN))
    ⟨pairs_finite hN,arrows_finite (projectivePairAction hN) (pairs_finite hN)⟩
    (s.stratum h3 i).1 (s.atlas_stratum_dimension h3 i)
  exact ⟨d,hd,he.trans (dimension_formula h3 i)⟩

def Dimensions (h3 : 3 ≤ N) (i : Index N) : Prop :=
  let k := count i
  let m := N - 3*k
  ∃ d : ℕ, topologicalKrullDim (s.stackComponents h3 i).val = (d : WithBot ℕ∞) ∧
    topologicalKrullDim (s.stackStratum i) = (d : WithBot ℕ∞) ∧
    (d : ℤ) = (k : ℤ) * (3 * (N : ℤ) - 8) + (m+2).choose 3 +
      (k : ℤ) * (10 + 6 * (m : ℤ) + 3 * ((m+1).choose 2 : ℤ)) - (N : ℤ)^2

theorem dimensions_of_cover (u : Slice.Cover s.pair) (h3 : 3 ≤ N) (i : Index N) :
    s.Dimensions h3 i := by
  obtain ⟨d,hd,he⟩ := s.component_of_cover u h3 i
  obtain ⟨e,hc,hf⟩ := s.stratum_of_cover u h3 i
  have : e = d := Int.ofNat_inj.mp (hf.trans he.symm)
  subst e
  exact ⟨d,hd,hc,he.trans (relativeDim_choose N (count i))⟩

end NcCubic.Paper.RelativePGL.Supports
