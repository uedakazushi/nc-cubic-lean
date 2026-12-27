/- A submersion has a neighbourhood in its image, also when its source is
cut out by one smooth equation. This step uses actual complex derivatives. -/
module
public import NcCubic.PaperFibresKernel
public import NcCubic.PaperIntegralsImplicit

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial BlockRank Filter Topology
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]

theorem image_near {g : E → Y} {x : E} (hg : AnalyticAt ℂ g x)
    (hs : Function.Surjective (fderiv ℂ g x)) {p : E → Prop}
    (hp : ∀ᶠ u in 𝓝 x, p u) : ∀ᶠ z in 𝓝 (g x), ∃ u, p u ∧ g u = z := by
  let := FiniteDimensional.complete ℂ E
  let := FiniteDimensional.complete ℂ Y
  have he := hg.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  rw [← he,Filter.eventually_map]
  exact hp.mono fun u hu => ⟨u,hu,rfl⟩

variable {K M : ℕ} {x : Space K M} {F D : Poly K M}

theorem level_near {g : Space K M → Y} (hg : AnalyticAt ℂ g x)
    (hx : eval x F = 0) (hD : eval x D ≠ 0) (hs : F = 0 ∨ differential F x ≠ 0)
    (hr : ∀ y, ∃ v, differential F x v = 0 ∧ fderiv ℂ g x v = y) :
    ∀ᶠ z in 𝓝 (g x), ∃ u, eval u F = 0 ∧ eval u D ≠ 0 ∧ g u = z := by
  have hd : ∀ᶠ u in 𝓝 x, eval u D ≠ 0 := (analyticAt_eval D x).continuousAt.eventually_ne hD
  rcases hs with rfl | hs
  · have hsur : Function.Surjective (fderiv ℂ g x) := by
      intro y
      obtain ⟨v,_,hv⟩ := hr y
      exact ⟨v,hv⟩
    exact (image_near hg hsur hd).mono fun _ ⟨u,hu,h⟩ => ⟨u,map_zero _,hu,h⟩
  obtain ⟨a,_,ha,_,ha0,_,had,he,_⟩ := Integrals.implicit_coordinates
    (analyticAt_eval F x) (fderiv_eval F x) (LinearMap.surjective hs)
  have hga : AnalyticAt ℂ g (a 0) := by rwa [ha0]
  have hsur : Function.Surjective (fderiv ℂ (g ∘ a) 0) := by
    intro y
    obtain ⟨v,hv,hv'⟩ := hr y
    refine ⟨⟨v,hv⟩,?_⟩
    rw [fderiv_comp 0 hga.differentiableAt ha.differentiableAt,
      ContinuousLinearMap.comp_apply,had,ha0]
    exact hv'
  have hat : Tendsto a (𝓝 0) (𝓝 x) := by simpa only [ha0] using ha.continuousAt.tendsto
  have hi := image_near (hga.comp ha) hsur (he.and (hat.eventually hd))
  rw [Function.comp_apply,ha0] at hi
  exact hi.mono fun _ ⟨u,⟨h₁,h₂⟩,h₃⟩ => ⟨a u,h₁.1.trans hx,h₂,h₃⟩

end NcCubic.Paper.Fibres.Dominant
