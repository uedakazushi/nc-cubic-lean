/- A local first-integral argument on every maximal-rank orbit. We can
work even at an active pivot with vanishing passive coordinates. -/
module
public import NcCubic.PaperIntegralsSection
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module
variable {k m : ℕ}

theorem eventually_constant {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {u : E → G} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ u y ∧ fderiv ℂ u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  have hd : DifferentiableOn ℂ u (Metric.ball x r) :=
    fun _ hy => (he hy).1.differentiableWithinAt
  have hz : Set.EqOn (fderiv ℂ u) 0 (Metric.ball x r) := fun _ hy => (he hy).2
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) fun _ hy =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected hd hz hy
      (Metric.mem_ball_self hr)

/-- A homogeneous-coordinate lift of an integral tangent vector is a
Hamiltonian direction plus some multiple of the radial direction. -/
theorem tangent_decomposition {F : Poly k m} {x v : Space k m}
    (h : (ℂ ∙ x).mkQ v ∈ (ambientSharp F x).range) :
    ∃ u ∈ (sharp m (grad F x)).range, ∃ c : ℂ, v = u + c • x := by
  obtain ⟨φ,hφ⟩ := h
  let ψ := (ℂ ∙ x).mkQ.dualMap φ
  let u := sharp m (grad F x) ψ
  have hv : v - u ∈ ℂ ∙ x := (Submodule.Quotient.eq _).mp hφ.symm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨u,⟨ψ,rfl⟩,c,by rw [hc,add_sub_cancel]⟩

/-- After a variable rescaling, holding a single nonzero coordinate
constant kills precisely that extra radial term. -/
theorem normalized_vertical {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    {x v : Space k m} {a b : ℂ} (ha : a ≠ 0) (j : Base k m)
    (hj : values (system f) (a • x) j ≠ 0)
    (h : (ℂ ∙ x).mkQ v ∈ (ambientSharp F x).range)
    (hz : differential (system f j) (a • x) (a • v + b • x) = 0) :
    dvalues (system f) (a • x) (a • v + b • x) = 0 := by
  obtain ⟨u,hu,c,rfl⟩ := tangent_decomposition h
  let t := c + b / a
  have he : a • (u + c • x) + b • x = a • u + t • (a • x) := by
    rw [smul_add,add_assoc,smul_comm a c,show t = c+b/a from rfl,add_smul,
      smul_smul (b/a), div_mul_cancel₀ _ ha]
  have hd (i : Base k m) : differential (system f i) (a • x) (a • u) = 0 := by
    have hv : dvalues (system f) x u = 0 := sharp_le_ker hsum x hu
    rw [differential_smul (weight_system hf i)]
    exact mul_eq_zero_of_right _ (congrFun hv i)
  rw [he,map_add,hd,zero_add,map_smul,differential_euler (weight_system hf j),smul_eq_mul] at hz
  have ht := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (weight_ne j) hj)
  rw [he,ht,zero_smul,add_zero]
  exact funext hd

/-- Every analytic map tangent to the Hamiltonian distribution is locally
constant after applying the weighted-projective first integrals. -/
theorem locally_constant_on_lift {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → Space k m}
    {z : E} (hg : AnalyticAt ℂ g z) (hz : g z ≠ 0) (hval : values (system f) (g z) ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, ∀ v, (ℂ ∙ g t).mkQ (fderiv ℂ g t v) ∈ (ambientSharp F (g t)).range) :
    ∀ᶠ t in 𝓝 z, partialPoint (values (system f) (g t)) =
      partialPoint (values (system f) (g z)) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hval
  obtain ⟨a,ha,haz,_,he⟩ := exists_analytic_section (weight_system hf) hz j hj
  let c := a ∘ g
  let u := c • g
  have hc : AnalyticAt ℂ c z := ha.comp hg
  have hu : AnalyticAt ℂ u z := hc.smul hg
  have hp : ∀ᶠ t in 𝓝 z, c t ≠ 0 ∧
      values (system f) (u t) j = values (system f) (g z) j :=
    (hg.continuousAt.eventually he).mono (fun _ ht => ⟨ht.1,ht.2.1⟩)
  have hdir : ∀ᶠ t in 𝓝 z, DifferentiableAt ℂ (values (system f) ∘ u) t ∧
      fderiv ℂ (values (system f) ∘ u) t = 0 := by
    filter_upwards [hp.eventually_nhds,hg.eventually_analyticAt,hc.eventually_analyticAt,
      hu.eventually_analyticAt,h] with t ht hgt hct hut hd
    have hh := (analyticAt_values (system f) (u t)).differentiableAt
    refine ⟨hh.comp t hut.differentiableAt,?_⟩
    have ht' : (fun y => eval (u y) (system f j)) =ᶠ[𝓝 t]
        Function.const E (values (system f) (g z) j) := ht.mono (fun _ h' => h'.2)
    have hz' : fderiv ℂ ((fun x => eval x (system f j)) ∘ u) t = 0 :=
      (Filter.EventuallyEq.fderiv_eq ht').trans (congrFun (fderiv_const _) t)
    rw [fderiv_comp t (analyticAt_eval _ _).differentiableAt hut.differentiableAt] at hz'
    rw [fderiv_comp t hh hut.differentiableAt]
    have hdu (v : E) : fderiv ℂ u t v = c t • fderiv ℂ g t v + fderiv ℂ c t v • g t := by
      rw [show u = c • g from rfl,fderiv_smul hct.differentiableAt hgt.differentiableAt]
      rfl
    ext1 v
    rw [ContinuousLinearMap.comp_apply,fderiv_values,hdu]
    apply normalized_vertical hsum hf ht.self_of_nhds.1 j _ (hd v)
    · have hv := DFunLike.congr_fun hz' v
      rw [ContinuousLinearMap.comp_apply,fderiv_eval,hdu] at hv
      exact hv
    · exact fun hn => hj (ht.self_of_nhds.2.symm.trans hn)
  filter_upwards [eventually_constant hdir,hp] with t ht hp'
  change values (system f) (c t • g t) = values (system f) (a (g z) • g z) at ht
  rw [haz,one_smul,show values (system f) (c t • g t) = _ from
    (show Graded (system f) from weight_system hf).scale _ _] at ht
  rw [← ht,partialPoint_scale hp'.1]

end NcCubic.Paper.Integrals
