/- Analytic continuation of a homogeneous polynomial along a connected
leaf, without any hypotheses on the active plane restrictions. -/
module
public import NcCubic.PaperClosureFibre

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Closure Integrals Filter Topology
variable {k m d : ℕ} {F : Poly k m} {f : Potentials k m} {S : Set (Point k m)}
  {p : Poly k m}

theorem projective_zero (hp : p.IsHomogeneous d) (x : Space k m) (hx : x ≠ 0) :
    eval (Projectivization.mk ℂ x hx).rep p = 0 ↔ eval x p = 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) x hx
  rw [← ha]
  change eval ((a : ℂ) • x) p = 0 ↔ _
  rw [Log.homogeneous_eval hp,mul_eq_zero,or_iff_right (pow_ne_zero _ a.ne_zero)]

def VanishesNear (S : Set (Point k m)) (p : Poly k m) (z : Point k m) : Prop :=
  ∀ᶠ y in 𝓝 z, y ∈ S → eval y.rep p = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {g : E → Space k m} {r : Point k m → E} {z : Point k m}

omit [NormedSpace ℂ E] in
theorem project_germ (hp : p.IsHomogeneous d) (hr : ContinuousAt r z) (hr0 : r z = 0)
    (hinv : ∀ᶠ y in 𝓝 z, y ∈ S → ∃ hy : g (r y) ≠ 0, Projectivization.mk ℂ (g (r y)) hy = y)
    (hzero : ∀ᶠ t in 𝓝 0, eval (g t) p = 0) : VanishesNear S p z := by
  have ht : Tendsto r (𝓝 z) (𝓝 0) := by simpa only [hr0] using hr.tendsto
  filter_upwards [hinv,ht.eventually hzero] with y hy he
  intro hs
  obtain ⟨hgy,hye⟩ := hy hs
  rw [← hye]
  exact (projective_zero hp _ hgy).mpr he

/-- If the local vanishing predicate holds sufficiently near the chart
centre, it holds at the centre as well. -/
theorem continue_back (hp : p.IsHomogeneous d) (hg : AnalyticAt ℂ g 0)
    (hr : ContinuousAt r z) (hr0 : r z = 0)
    (hstay : ∀ᶠ t in 𝓝 0, ∃ ht : g t ≠ 0, Projectivization.mk ℂ (g t) ht ∈ S)
    (hinv : ∀ᶠ y in 𝓝 z, y ∈ S → ∃ hy : g (r y) ≠ 0, Projectivization.mk ℂ (g (r y)) hy = y) :
    ∀ᶠ y in 𝓝 z, y ∈ S → VanishesNear S p y → VanishesNear S p z := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨u,hu,h⟩ := Metric.eventually_nhds_iff.mp (hstay.and hg.eventually_analyticAt)
  have hb := Metric.ball_mem_nhds (0:E) hu
  have ht : Tendsto r (𝓝 z) (𝓝 0) := by simpa only [hr0] using hr.tendsto
  filter_upwards [hinv,ht hb] with y hy hby
  intro hys hy0
  obtain ⟨hgy,hye⟩ := hy hys
  have hcont : ContinuousAt (project z ∘ g) (r y) :=
    (continuousAt_project z hgy).comp (h hby).2.continuousAt
  have hyt : Tendsto (project z ∘ g) (𝓝 (r y)) (𝓝 y) := by
    simpa only [Function.comp_apply,project_of_ne z hgy,hye] using hcont.tendsto
  have hzero : (fun t => eval (g t) p) =ᶠ[𝓝 (r y)] (fun _ => 0) := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hby,hyt.eventually hy0] with t ht hm
    obtain ⟨hgt,hst⟩ := (h ht).1
    rw [Function.comp_apply,project_of_ne z hgt] at hm
    exact (projective_zero hp _ hgt).mp (hm hst)
  have han : AnalyticOnNhd ℂ (fun t => eval (g t) p) (Metric.ball 0 u) :=
    fun _ hx => (analytic_eval p _).comp (h hx).2
  have hall := han.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball (0:E) u).isPreconnected hby hzero
  exact project_germ hp hr hr0 hinv (eventually_of_mem hb fun _ hx => hall hx)

theorem continuation (hs : SymplecticLeaf F f S) (hp : p.IsHomogeneous d)
    {z : Point k m} (hz : z ∈ S) (h : VanishesNear S p z) :
    ∀ y ∈ coneOver S, eval y p = 0 := by
  have hloc : IsLocallyConstant (fun v : S => VanishesNear S p v.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    rintro ⟨q,hq⟩
    induction q using Projectivization.ind with
    | h x hx =>
      let a := Projectivization.mk ℂ x hx
      have ht : ContinuousAt (Subtype.val : S → Point k m) ⟨a,hq⟩ :=
        continuous_subtype_val.continuousAt
      obtain ⟨g,r,hg,_,hr,_,hr0,_,hl,hi⟩ := (hs.charts x hx hq).1
      have hb := continue_back hp hg hr hr0
        (hl.mono fun _ ht => ⟨ht.choose,ht.choose_spec.2.1⟩) hi
      by_cases ha : VanishesNear S p a
      · filter_upwards [ht.eventually ha.eventually_nhds] with y hy
        exact propext (iff_of_true hy ha)
      · filter_upwards [ht.eventually hb] with y hy
        exact propext (iff_of_false (fun h => ha (hy y.property h)) ha)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs.connected.isPreconnected
  rintro y ⟨hy,hyS⟩
  have he := hloc.apply_eq_of_preconnectedSpace ⟨_,hyS⟩ ⟨z,hz⟩
  have hm : VanishesNear S p (Projectivization.mk ℂ y hy) := he.symm ▸ h
  exact (projective_zero hp _ hy).mp (hm.self_of_nhds hyS)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous core of one analytic germ contains all the fibre
equations. Every polynomial in this core vanishes on the whole lifted
leaf, even if the fibre has several irreducible components. -/
theorem intermediate {σ : Type} [Fintype σ] (hs : SymplecticLeaf F f S)
    (L : (σ → ℂ) →ₗ[ℂ] Space k m) (hL : Function.Injective L) (hl : coneOver S ⊆ L.range)
    {I : Ideal (RingOf σ)} (hh : I.IsHomogeneous (homogeneousSubmodule σ ℂ))
    (hI : I ≤ vanishingIdeal ℂ (L ⁻¹' coneOver S)) :
    ∃ J : Join.GrIdeal σ, J.toIdeal.IsPrime ∧ I ≤ J.toIdeal ∧
      J.toIdeal ≤ vanishingIdeal ℂ (L ⁻¹' coneOver S) := by
  obtain ⟨R,hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  obtain ⟨q,hq⟩ := hs.connected.nonempty
  induction q using Projectivization.ind with
  | h x hx =>
    obtain ⟨g,r,hg,_,hr,_,hr0,_,hstay,hi⟩ := (hs.charts x hx hq).1
    let γ := R.toContinuousLinearMap ∘ g
    have hγ : AnalyticAt ℂ γ 0 := (R.toContinuousLinearMap.analyticAt _).comp hg
    let J := (germ γ).homogeneousCore (homogeneousSubmodule σ ℂ)
    have hsub : I ≤ germ γ := by
      intro p hp
      rw [mem_germ]
      filter_upwards [hstay] with t ht
      obtain ⟨ht,_,hst,_⟩ := ht
      have hm : g t ∈ coneOver S := ⟨ht,hst⟩
      obtain ⟨y,hy⟩ := hl hm
      have he : L (γ t) = g t := by
        change L (R (g t)) = g t
        rw [← hy,show R (L y) = y from DFunLike.congr_fun hR y]
      simpa only [aeval_eq_eval] using
        mem_vanishingIdeal_iff.mp (hI hp) (γ t) (Set.mem_preimage.mpr (he.symm ▸ hm))
    refine ⟨J,(germ_prime hγ).homogeneousCore,
      hh.toIdeal_homogeneousCore_eq_self.symm.trans_le (Ideal.homogeneousCore_mono _ hsub),?_⟩
    intro p hp
    have hmem (d : ℕ) : homogeneousComponent d p ∈ vanishingIdeal ℂ (L ⁻¹' coneOver S) := by
      have hm := homogeneousComponent_mem_of_mem J.isHomogeneous hp d
      have hd : (pull R (homogeneousComponent d p)).IsHomogeneous d :=
        (gradedPull R).map_mem (homogeneousComponent_mem _ _)
      have hz : ∀ᶠ t in 𝓝 0, eval (g t) (pull R (homogeneousComponent d p)) = 0 := by
        simp only [eval_pull]
        exact mem_germ.mp (Ideal.toIdeal_homogeneousCore_le _ _ hm)
      have hall := continuation hs hd hq (project_germ hd hr hr0 hi hz)
      apply mem_vanishingIdeal_iff.mpr
      intro y hy
      have he := hall (L y) hy
      rwa [eval_pull,show R (L y) = y from DFunLike.congr_fun hR y,← aeval_eq_eval] at he
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => hmem d

end NcCubic.Paper.Residual
