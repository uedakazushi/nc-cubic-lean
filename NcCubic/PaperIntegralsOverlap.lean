/- The formulas on the normalized slices define one analytic form. The
scalar relating two normalized lifts is locally constant. -/
module
public import NcCubic.PaperIntegralsInverse
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module Matrix
variable {k m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem normalized_overlap {f : Potentials k m} (hf : ∀ s, (f s).IsHomogeneous 3)
    {g h : E → Space k m} {t : E} (hg : ContinuousAt g t) (hh : ContinuousAt h t)
    (hgn : g t ≠ 0) (hhn : h t ≠ 0) (hz : values (system f) (g t) ≠ 0)
    (he : ∀ᶠ y in 𝓝 t, values (system f) (g y) = values (system f) (g t) ∧
      values (system f) (h y) = values (system f) (h t) ∧ ∃ a : ℂ, a • g y = h y) :
    ∃ a : ℂ, a ≠ 0 ∧ h =ᶠ[𝓝 t] a • g := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hgn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  change g t i ≠ 0 at hi
  change values (system f) (g t) j ≠ 0 at hj
  let a : E → ℂ := fun y => h y i / g y i
  have hc : ContinuousAt a t := ((continuous_apply i).continuousAt.comp hh).div
    ((continuous_apply i).continuousAt.comp hg) hi
  have ha : ∀ᶠ y in 𝓝 t, h y = a y • g y := by
    filter_upwards [he,((continuous_apply i).continuousAt.comp hg).eventually_ne hi]
      with y hy hyi
    obtain ⟨b,hb⟩ := hy.2.2
    have heq : a y = b := by
      change g y i ≠ 0 at hyi
      change h y i / g y i = b
      rw [← hb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hyi]
    rw [heq,hb]
  have hat : a t ≠ 0 := fun h0 => hhn (by rw [ha.self_of_nhds,h0,zero_smul])
  refine ⟨a t,hat,?_⟩
  filter_upwards [he,ha,hc.eventually (cube_isolated (a t))] with y hy hay hi'
  have hp := hy.2.1
  have hpg : Graded (system f) := weight_system hf
  rw [hay,ha.self_of_nhds,hpg.scale,hpg.scale,hy.1] at hp
  have hw : a y ^ weight j = a t ^ weight j := mul_right_cancel₀ hj (congrFun hp j)
  have heq : a y = a t := by
    rcases weight_cases j with h|h
    · simpa [h] using hw
    · exact hi' (by simpa [h] using hw)
  exact hay.trans (congrArg (fun c => c • g y) heq)

theorem vertical_derivative {f : Potentials k m} {g : E → Space k m} {t : E}
    (hg : AnalyticAt ℂ g t)
    (he : ∀ᶠ y in 𝓝 t, values (system f) (g y) = values (system f) (g t))
    (v : E) : fderiv ℂ g t v ∈ Vertical f (g t) := by
  have hh : values (system f) ∘ g =ᶠ[𝓝 t] Function.const E (values (system f) (g t)) := he
  have hd : fderiv ℂ (values (system f) ∘ g) t = 0 :=
    hh.fderiv_eq.trans (congrFun (fderiv_const _) t)
  rw [fderiv_comp t (analyticAt_values _ _).differentiableAt hg.differentiableAt] at hd
  have hv := DFunLike.congr_fun hd v
  rw [ContinuousLinearMap.comp_apply,fderiv_values] at hv
  exact hv

theorem pullback_overlap {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3)
    {i j : Fin k → Fin 3} {g h : E → Space k m} {t : E}
    (hg : AnalyticAt ℂ g t) (hh : AnalyticAt ℂ h t)
    (hgn : g t ≠ 0) (hhn : h t ≠ 0) (hr : RegularAt F (g t))
    (hi : Valid F i (g t)) (hj : Valid F j (h t))
    (he : ∀ᶠ y in 𝓝 t, values (system f) (g y) = values (system f) (g t) ∧
      values (system f) (h y) = values (system f) (h t) ∧ ∃ a : ℂ, a • g y = h y) :
    pullback (twoForm F j) h t = pullback (twoForm F i) g t := by
  obtain ⟨a,ha,hag⟩ := normalized_overlap hf hg.continuousAt hh.continuousAt hgn hhn
    ((regular_iff hsum hf _).mp hr).2 he
  have hdt : fderiv ℂ h t = a • fderiv ℂ g t :=
    hag.fderiv_eq.trans (fderiv_const_smul hg.differentiableAt a)
  have ht : h t = a • g t := hag.self_of_nhds
  rw [ht] at hj
  ext1 v
  let w : Fin 2 → Vertical f (g t) :=
    fun l => ⟨_,vertical_derivative hg (he.mono fun _ hy => hy.1) (v l)⟩
  rw [pullback,pullback,ht,hdt,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : (a • fderiv ℂ g t) ∘ v = ![a • (w 0).val,a • (w 1).val] := by
    funext l; fin_cases l <;> rfl
  have h2 : fderiv ℂ g t ∘ v = ![(w 0).val,(w 1).val] := by
    funext l; fin_cases l <;> rfl
  rw [h1,h2]
  exact compatible hsum hf hF hr ha hi hj _ _

theorem pullback_analytic {F : Poly k m} {i : Fin k → Fin 3} {g : E → Space k m} {t : E}
    (hg : AnalyticAt ℂ g t) (hi : Valid F i (g t)) (v : Fin 2 → E) :
    AnalyticAt ℂ (fun y => pullback (twoForm F i) g y v) t := by
  have hc (l : Fin 2) (p : BlockIndex k m) :
      AnalyticAt ℂ (fun y => fderiv ℂ g y (v l) p) t := by
    have hh : AnalyticAt ℂ (fun y => fderiv ℂ g y (v l)) t :=
      ((ContinuousLinearMap.apply ℂ (Space k m) (v l)).analyticAt _).comp hg.fderiv
    exact ((ContinuousLinearMap.proj p : Space k m →L[ℂ] ℂ).analyticAt _).comp hh
  simp only [pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,twoForm,
    ContinuousAlternatingMap.sum_apply,summand,ContinuousAlternatingMap.smul_apply]
  apply Finset.analyticAt_fun_sum
  intro s _
  apply ((factor_analytic (hi s)).comp hg).smul
  change AnalyticAt ℂ (fun y => areaAlg m s (i s) (fderiv ℂ g y ∘ v)) t
  simp only [areaAlg_apply,Function.comp_apply]
  exact ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))

end NcCubic.Paper.Integrals
