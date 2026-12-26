/- The punctured cone detects equality in the graded ring. First use
reducedness on each normalized slice, then cancel vertex torsion. -/
module

public import NcCubic.PaperVanishingChart
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.GradedAlgebra.Radical

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
open ResidualZero (slice)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n : ℕ} (Z : Variety r n)

theorem saturated {f : S r} (h : ∀ a : Idx r, ∃ k : ℕ, X a ^ k * f ∈ Z.ideal.toIdeal) :
    f ∈ Z.ideal.toIdeal := by
  have hc : origin r ≤ (Z.ideal.toIdeal.colon {f}).radical := by
    rw [Ideal.span_le,Set.range_subset_iff]
    intro a
    obtain ⟨k,hk⟩ := h a
    exact ⟨k,Submodule.mem_colon_singleton.mpr hk⟩
  have hd : Module.depth (S r) (origin r) (S r ⧸ Z.ideal.toIdeal) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp) Z.ci_depth)
  obtain ⟨x,hx,hr⟩ :=
    Stacks.Depth.ModNonzerodivisor.exists_mem_isSMulRegular_of_depth_ne_zero _ hd
  obtain ⟨k,hk⟩ := hc hx
  rw [Submodule.mem_colon_singleton,smul_eq_mul,← Ideal.Quotient.eq_zero_iff_mem,map_mul] at hk
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hr.pow k
  change x^k • _ = x^k • (0 : S r ⧸ Z.ideal.toIdeal)
  rw [smul_zero]
  exact hk

theorem radical : Z.ideal.toIdeal.IsRadical := by
  intro f hf
  apply (mem_iff_homogeneousComponent_mem Z.ideal.isHomogeneous f).mpr
  intro d
  have hh := homogeneousComponent_mem_of_mem Z.ideal.isHomogeneous.radical hf d
  apply Z.saturated
  intro a
  apply Z.clear a (homogeneousComponent_isHomogeneous _ _)
  have hs := (Ideal.isRadical_iff_quotient_reduced (slice Z.ideal a)).mpr (Z.chart_reduced a)
  exact hs (Ideal.radical_mono (show Z.ideal.toIdeal ≤ slice Z.ideal a from le_sup_left) hh)

theorem detect {f : S r} (h : ∀ x : Z.Point, eval x.coord f = 0) : f ∈ Z.ideal.toIdeal := by
  apply Z.saturated
  intro a
  refine ⟨1,?_⟩
  apply Z.radical
  rw [pow_one,← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_eq_eval,map_mul,eval_X]
  by_cases hz : x = 0
  · simp [hz]
  · have he : ∀ i, eval x (Z.F i) = 0 := fun i =>
      hx _ (by rw [← Z.presentation.ideal]; exact Ideal.subset_span (Set.mem_range_self i))
    exact mul_eq_zero_of_right _ (h ⟨x,hz,he⟩)

end NcCubic.Paper.LowTwist.Variety
