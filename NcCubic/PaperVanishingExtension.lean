/- A depth-two extension criterion tested at nonzero closed points of
the cone. The target is allowed to be an infinite module. -/
module

public import NcCubic.PaperVanishingReduced

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} (Z : Variety r n)
    {M N : Type} [AddCommGroup M] [Module (S r) M] [Module.Finite (S r) M]
    [AddCommGroup N] [Module (S r) N]

theorem extend (h : (2 : ℕ∞) ≤ Module.depth (S r) (origin r) M) (f : M →ₗ[S r] N)
    (hf : Function.Injective f)
    (hn : ∀ v : N, (∀ a : Idx r, ∃ k : ℕ, (X a : S r)^k • v = 0) → v = 0)
    (hi : ∀ p ∈ Z.ideal.toIdeal, ∀ v : N, p • v = 0)
    (v : N) (hv : ∀ x : Z.Point, ∃ p : S r, eval x.coord p ≠ 0 ∧ p • v ∈ f.range) :
    v ∈ f.range := by
  apply ResidualZero.Hartogs.saturated h f hf
    (fun w hw => hn w fun a => hw (X a) (Ideal.subset_span (Set.mem_range_self a))) v
  let J := f.range.colon {v}
  have hc : origin r ≤ J.radical := by
    rw [Ideal.span_le,Set.range_subset_iff,← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro a
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [aeval_eq_eval,eval_X]
    by_cases hz : x = 0
    · simp [hz]
    have he : ∀ i, eval x (Z.F i) = 0 := by
      intro i
      apply hx
      rw [Submodule.mem_colon_singleton,hi _ (by
        rw [← Z.presentation.ideal]
        exact Ideal.subset_span (Set.mem_range_self i))]
      exact Submodule.zero_mem _
    obtain ⟨p,hp,hv⟩ := hv ⟨x,hz,he⟩
    exact False.elim (hp (hx _ (Submodule.mem_colon_singleton.mpr hv)))
  intro a ha
  obtain ⟨k,hk⟩ := hc ha
  exact ⟨k,Submodule.mem_colon_singleton.mp hk⟩

end NcCubic.Paper.LowTwist.Variety
