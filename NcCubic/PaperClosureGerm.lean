/- The polynomial ideal of an analytic germ is prime by the identity
theorem. This lets us compare the Zariski closure of a single analytic
component to the scheme cut out by the fibre equations. -/
module
public import NcCubic.PaperClosureProduct
public import NcCubic.PaperIntegralsImplicit

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analytic_germ_product {f g : E → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ x in 𝓝 0, f x * g x = 0) :
    (∀ᶠ x in 𝓝 0, f x = 0) ∨ (∀ᶠ x in 𝓝 0, g x = 0) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (he.and (hf.eventually_analyticAt.and hg.eventually_analyticAt))
  have hr' := Metric.ball_mem_nhds (0 : E) hr
  by_cases hne : ∃ t ∈ Metric.ball (0:E) r, f t ≠ 0
  · right
    obtain ⟨t,ht,hft⟩ := hne
    have h₀ : g =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [Metric.isOpen_ball.eventually_mem ht,
        (h ht).2.1.continuousAt.eventually_ne hft] with x hx hfx
      exact (mul_eq_zero.mp (h hx).1).resolve_left hfx
    have hga : AnalyticOnNhd ℂ g (Metric.ball 0 r) := fun _ hx => (h hx).2.2
    have hall := hga.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (convex_ball (0:E) r).isPreconnected ht h₀
    exact eventually_of_mem hr' fun _ hx => hall hx
  · exact Or.inl (eventually_of_mem hr' fun x hx => not_not.mp (fun hn => hne ⟨x,hx,hn⟩))

variable {σ : Type}

def germ (γ : E → σ → ℂ) : Ideal (RingOf σ) where
  carrier := {p | ∀ᶠ x in 𝓝 0, eval (γ x) p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    exact (hp.and hq).mono fun x hx => by rw [map_add,hx.1,hx.2,add_zero]
  smul_mem' := by
    intro a f hf
    exact hf.mono fun t ht => by rw [smul_eq_mul,map_mul,ht,mul_zero]

omit [NormedSpace ℂ E] in
theorem mem_germ {γ : E → σ → ℂ} {p : RingOf σ} :
    p ∈ germ γ ↔ ∀ᶠ x in 𝓝 0, eval (γ x) p = 0 := Iff.rfl

variable [Fintype σ]

theorem analytic_eval (p : RingOf σ) (x : σ → ℂ) :
    AnalyticAt ℂ (fun y => eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ).analyticAt x)

theorem germ_prime {γ : E → σ → ℂ} (hγ : AnalyticAt ℂ γ 0) : (germ γ).IsPrime := by
  have ha (p : RingOf σ) : AnalyticAt ℂ (fun t => eval (γ t) p) 0 :=
    (analytic_eval p _).comp hγ
  constructor
  · intro h
    have hm : (1 : RingOf σ) ∈ germ γ := by rw [h]; trivial
    exact one_ne_zero ((map_one _).symm.trans (mem_germ.mp hm).self_of_nhds)
  · intro f g he
    exact analytic_germ_product (ha f) (ha g) ((mem_germ.mp he).mono fun t ht =>
      (map_mul _ _ _).symm.trans ht)

end NcCubic.Paper.Closure
