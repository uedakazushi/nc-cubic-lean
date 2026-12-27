/- Compute the Krull dimension of each component of the point
space, in both the framed and the projective presentations. The
input is precisely a covering étale slice of the given groupoid. -/
module
public import NcCubic.StackQuotientFiniteDimension
public import NcCubic.PaperStackRelativePoints
public import NcCubic.PaperRelativePGLStackPoints

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient Relative FermatDimensions
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}}

namespace RelativeStack
open RelativeScheme
variable (hN : 0 < N) (H : Suitable C (pairPresentation hN))

theorem atlas_dimension (h3 : 3 ≤ N) (i : Index N) :
    topologicalKrullDim (H.atlas ⁻¹' (classify hN H h3 i).val) =
      (pairDimension N (count i) : WithBot ℕ∞) := by
  let T := (classify hN H h3 i).val
  let e : (toStack hN H ⁻¹' T) ≃ₜ (H.atlas ⁻¹' T) :=
    (space hN).symm.subtype (fun _ => Iff.rfl)
  exact e.isHomeomorph.topologicalKrullDim_eq.symm.trans
    ((atlas hN H).dimension_preimage h3 i)

theorem component_of_cover (u : Slice.Cover H) (h3 : 3 ≤ N) (i : Index N) :
    ∃ d : ℕ, topologicalKrullDim (classify hN H h3 i).val = (d : WithBot ℕ∞) ∧
      (d : ℤ) = relativeDim N (count i) := by
  obtain ⟨d,hd,he⟩ := Dim.dimension_of_preimage H u (N^2)
    (source_relative hN (pairAction hN)) (finite_pair hN)
    (isClosed_of_mem_irreducibleComponents _ (classify hN H h3 i).property)
    (atlas_dimension hN H h3 i)
  exact ⟨d,hd,by rw [he,Nat.cast_pow,pairDimension_formula h3 (count_le i)]⟩
end RelativeStack

namespace RelativePGL.Supports
variable {hN : 0 < N} (s : Supports C hN)

abbrev stackComponents (h3 : 3 ≤ N) :=
  classify hN s.pair.atlas (s.pair.atlas_chart
    (source_smooth hN (projectivePairAction hN))) h3

theorem component_of_cover (u : Slice.Cover s.pair) (h3 : 3 ≤ N) (i : Index N) :
    ∃ d : ℕ, topologicalKrullDim (s.stackComponents h3 i).val = (d : WithBot ℕ∞) ∧
      (d : ℤ) = relativeDim N (count i) := by
  have hm : topologicalKrullDim (s.pair.atlas ⁻¹' (s.stackComponents h3 i).val) =
      (projectiveDimension N (count i) : WithBot ℕ∞) := by
    rw [stackComponents,classify_preimage,component_dimension]
  obtain ⟨d,hd,he⟩ := Dim.dimension_of_preimage s.pair u (N^2-1)
    (source_dimension hN (projectivePairAction hN))
    ⟨pairs_finite hN,arrows_finite (projectivePairAction hN) (pairs_finite hN)⟩
    (isClosed_of_mem_irreducibleComponents _ (s.stackComponents h3 i).property) hm
  exact ⟨d,hd,he.trans (dimension_formula h3 i)⟩
end RelativePGL.Supports
end NcCubic.Paper
