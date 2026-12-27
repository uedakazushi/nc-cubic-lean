/- Agreement of the two dimension calculations. One uses
the weighted presentation of the ambient stack, the other the
restrictions of both presentations to the reduced rank stratum. -/
module
public import NcCubic.StackQuotientSliceExistence
public import NcCubic.PaperRelativePGLReducedDM
public import NcCubic.PaperStackRelativeStratumDimension

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient Relative FermatDimensions
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}}

namespace RelativeStack
open RelativeScheme
variable (hN : 0 < N) (H : Suitable C (pairPresentation hN))

theorem component_dimension (h3 : 3 ≤ N) (i : Index N) :
    ∃ d : ℕ, topologicalKrullDim (classify hN H h3 i).val = (d : WithBot ℕ∞) ∧
      (d : ℤ) = relativeDim N (count i) := by
  obtain ⟨v⟩ := Slice.exists_cover H (source_smooth hN (pairAction hN)) (absolute_pair hN)
  exact component_of_cover hN H v h3 i
end RelativeStack

namespace RelativePGL.Stratum
variable {hN : 0 < N} (s : Supports C hN) (u : Suitable C (RelativeScheme.pairPresentation hN))

/-- Both ambient component closures and both restricted stacks
have the same dimension as the generic rank stratum. -/
theorem common_dimension (h3 : 3 ≤ N) (i : Index N) :
    ∃ d : ℕ,
      topologicalKrullDim (s.stackComponents h3 i).val = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (RelativeStack.classify hN u h3 i).val = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (s.stackStratum i) = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (projectiveSite s i h3).points = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (framedSite u i h3).points = (d : WithBot ℕ∞) ∧
      (d : ℤ) = relativeDim N (count i) := by
  obtain ⟨v⟩ := Slice.exists_cover s.pair (source_smooth hN (projectivePairAction hN))
    (pair_absolute hN)
  obtain ⟨d,h₁,e⟩ := s.component_of_cover v h3 i
  obtain ⟨a,h₂,ha⟩ := RelativeStack.component_dimension hN u h3 i
  obtain ⟨b,h₃,hb⟩ := s.stratum_of_cover v h3 i
  obtain ⟨c,h₄,h₅,hc⟩ := restricted_dimension s u i h3 v
  have : a = d := Int.ofNat_inj.mp (ha.trans e.symm)
  subst a
  have : b = d := Int.ofNat_inj.mp (hb.trans e.symm)
  subst b
  have : c = d := Int.ofNat_inj.mp (hc.trans e.symm)
  subst c
  exact ⟨d,h₁,h₂,h₃,h₄,h₅,e⟩
end RelativePGL.Stratum
end NcCubic.Paper
