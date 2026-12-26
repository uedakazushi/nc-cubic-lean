/- Zariski density from the correct analytic dimension. This applies to
a single connected component, even if it is much smaller than the whole
affine fibre in the ordinary topology. -/
module
public import NcCubic.PaperClosureCoordinates
public import NcCubic.PaperClosureFlag

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Filter Topology Module
variable {σ τ : Type} [Fintype σ] [Fintype τ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem dense_of_immersion {g : E → σ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hi : Function.Injective (fderiv ℂ g 0)) {Z : Set (σ → ℂ)} (hz : ∀ᶠ t in 𝓝 0, g t ∈ Z)
    {I : Ideal (RingOf σ)} (hI : I.IsPrime) (hsub : I ≤ vanishingIdeal ℂ Z)
    (hd : I.height + finrank ℂ E = (Nat.card σ : ℕ∞)) :
    vanishingIdeal ℂ Z = I := by
  obtain ⟨γ,p,hγ,hp,h⟩ := parameter_polynomials rfl hg hi
  have he : vanishingIdeal ℂ Z ≤ germ γ := by
    intro f hf
    rw [mem_germ]
    filter_upwards [h (· ∈ Z) hz] with t ht
    simpa only [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hf _ ht
  have hm := ideal_of_chart hγ hp hI (hsub.trans he) (by simpa using hd)
  exact le_antisymm (he.trans hm.ge) hsub

omit [FiniteDimensional ℂ E] in
/-- Restricting an ambient immersion into a fixed linear subspace preserves
its derivative rank. -/
theorem lift_immersion {g : E → σ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hi : Function.Injective (fderiv ℂ g 0))
    (L : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)) (hL : Function.Injective L)
    (hr : ∀ᶠ t in 𝓝 0, g t ∈ L.range) :
    ∃ u : E → τ → ℂ, AnalyticAt ℂ u 0 ∧ Function.Injective (fderiv ℂ u 0) ∧
      L ∘ u =ᶠ[𝓝 0] g := by
  obtain ⟨R,hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let u := R.toContinuousLinearMap ∘ g
  have hu : AnalyticAt ℂ u 0 := (R.toContinuousLinearMap.analyticAt _).comp hg
  have he : L.toContinuousLinearMap ∘ u =ᶠ[𝓝 0] g := by
    filter_upwards [hr] with t ht
    obtain ⟨y,hy⟩ := ht
    change L (R (g t)) = g t
    rw [← hy]
    exact congrArg L (DFunLike.congr_fun hR y)
  refine ⟨u,hu,?_,he⟩
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp 0 L.toContinuousLinearMap.differentiableAt hu.differentiableAt] at hd
  intro a b hab
  apply hi
  rw [← hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hab]

end NcCubic.Paper.Closure
