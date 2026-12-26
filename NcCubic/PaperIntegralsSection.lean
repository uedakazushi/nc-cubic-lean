/- A local holomorphic slice of the scalar action. First normalize in a
standard projective chart, then hold one of the weighted coordinates
fixed. Even at a weight-three pivot, no global cube root is required. -/
module
public import NcCubic.PaperIntegralsTopology
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial
variable {k m : ℕ}

theorem weight_cases (i : Base k m) : weight i = 1 ∨ weight i = 3 := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem weight_ne (i : Base k m) : (weight i : ℂ) ≠ 0 := by
  rcases weight_cases i with h|h <;> norm_num [h]

theorem cube_isolated (a : ℂ) : ∀ᶠ b in 𝓝 a, b^3 = a^3 → b = a := by
  by_cases h : a = 0
  · subst a
    simp
  have hn : a^2 + a*a + a^2 ≠ 0 := by
    rw [show a^2 + a*a + a^2 = 3*a^2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)
  have hc : Continuous (fun b : ℂ => b^2 + b*a + a^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne hn] with b hb
  intro he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right hb
  rw [show (b-a)*(b^2+b*a+a^2) = b^3-a^3 by ring,he,sub_self]

/-- A single orbit meets the chosen normalized slice in a discrete set
(the residual scalar group has order one or three). -/
theorem orbit_isolated (z : Values k m) (j : Base k m) (hj : z j ≠ 0) :
    ∀ᶠ w in 𝓝 z, partialPoint w = partialPoint z → w j = z j → w = z := by
  have hz : z ≠ 0 := fun h => hj (congrFun h j)
  have he (i : Base k m) : ∀ᶠ w : Values k m in 𝓝 z, w i^3 = z i^3 → w i = z i :=
    (continuous_apply i).continuousAt.eventually (cube_isolated (z i))
  filter_upwards [eventually_all.mpr he] with w hw
  intro hp hpiv
  have hw0 : w ≠ 0 := fun h => hj (hpiv.symm.trans (congrFun h j))
  rw [partialPoint_of_ne hw0,partialPoint_of_ne hz,Option.some.injEq] at hp
  obtain ⟨a,_,ha⟩ := (point_eq hw0 hz).mp hp
  have hpw : a ^ weight j = 1 :=
    mul_right_cancel₀ hj (((congrFun ha j).trans hpiv).trans (one_mul _).symm)
  have ha3 : a ^ 3 = 1 := by
    rcases weight_cases j with h|h
    · rw [h,pow_one] at hpw
      rw [hpw,one_pow]
    · rwa [h] at hpw
  funext i
  apply hw i
  rw [← ha,scale,mul_pow,← pow_mul,Nat.mul_comm, pow_mul,ha3,one_pow,one_mul]

def correction (d : ℕ) (b c : ℂ) : ℂ := Complex.exp (Complex.log (b/c) / d)

theorem correction_pow {d : ℕ} (hd : (d : ℂ) ≠ 0) {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) :
    correction d b c ^ d * c = b := by
  rw [correction,← Complex.exp_nat_mul,mul_div_cancel₀ _ hd,Complex.exp_log (div_ne_zero hb hc)]
  exact div_mul_cancel₀ _ hc

theorem correction_self (d : ℕ) {b : ℂ} (hb : b ≠ 0) : correction d b b = 1 := by
  simp [correction,div_self hb]

theorem correction_analytic {d : ℕ} (hd : (d : ℂ) ≠ 0) {b : ℂ} (hb : b ≠ 0) :
    AnalyticAt ℂ (correction d b) b := by
  have h : AnalyticAt ℂ (fun c => b / c) b :=
    (analyticAt_const (v := b)).div analyticAt_id hb
  exact ((h.clog (by simp [div_self hb])).div (analyticAt_const (v := (d:ℂ))) hd).cexp'

theorem exists_analytic_section {p : Base k m → Poly k m} (hp : Graded p)
    {x : Space k m} (hx : x ≠ 0) (j : Base k m) (hj : values p x j ≠ 0) :
    ∃ a : Space k m → ℂ, AnalyticAt ℂ a x ∧ a x = 1 ∧
      (∀ y (c : ℂ), c ≠ 0 → a (c • y) • (c • y) = a y • y) ∧
      ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ values p (a y • y) j = values p x j ∧
        (partialPoint (values p y) = partialPoint (values p x) →
          values p (a y • y) = values p x) ∧
        (values p y = values p x → a y • y = y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let r : Space k m → ℂ := fun y => x i / y i
  let b := values p x j
  let u : Space k m → ℂ := fun y => eval (r y • y) (p j)
  let a : Space k m → ℂ := fun y => correction (weight j) b (u y) * r y
  have hr : AnalyticAt ℂ r x :=
    (analyticAt_const (v := x i)).div
      ((ContinuousLinearMap.proj i : Space k m →L[ℂ] ℂ).analyticAt x) hi
  have hrx : r x = 1 := div_self hi
  have hu : AnalyticAt ℂ u x := (analyticAt_eval (p j) _).comp (hr.smul analyticAt_id)
  have hux : u x = b := by simp [u,hrx,b,values]
  have hub : u x ≠ 0 := hux.symm ▸ hj
  have hca : AnalyticAt ℂ (correction (weight j) b) (u x) :=
    hux.symm ▸ correction_analytic (weight_ne j) hj
  have ha : AnalyticAt ℂ a x := (hca.comp hu).mul hr
  have hax : a x = 1 := by simp [a,hux,hrx,correction_self _ (show b ≠ 0 from hj)]
  have hval : ContinuousAt (fun y => values p (a y • y)) x :=
    ((analyticAt_values p _).comp (ha.smul analyticAt_id)).continuousAt
  have hl : Tendsto (fun y => values p (a y • y)) (𝓝 x) (𝓝 (values p x)) := by
    simpa only [ContinuousAt,hax,one_smul] using hval
  have hpow : ∀ᶠ c in 𝓝 (1:ℂ), c ^ weight j = 1 → c = 1 := by
    rcases weight_cases j with h|h
    · simp [h]
    · simpa [h] using cube_isolated 1
  refine ⟨a,ha,hax,?_,?_⟩
  · intro y c hc
    have he : r (c • y) • (c • y) = r y • y := by
      rw [smul_smul]
      congr 1
      simp only [r,Pi.smul_apply,smul_eq_mul]
      by_cases h : y i = 0
      · simp [h]
      · field_simp
    have huc : u (c • y) = u y := congrArg (fun v => eval v (p j)) he
    simp only [a,huc,mul_smul,he]
  · have hn : Tendsto a (𝓝 x) (𝓝 1) := hax ▸ ha.continuousAt
    filter_upwards [ha.continuousAt.eventually_ne (show a x ≠ 0 by rw [hax]; exact one_ne_zero),
      hu.continuousAt.eventually_ne hub,hl.eventually (orbit_isolated _ j hj),
      hn.eventually hpow] with y hay huy hiso hcy
    have hv : values p (a y • y) j = values p x j := by
      change eval ((correction (weight j) b (u y) * r y) • y) (p j) = b
      rw [mul_smul,homogeneous_eval (hp j)]
      exact correction_pow (weight_ne j) hj huy
    refine ⟨hay,hv,?_,?_⟩
    · intro he
      apply hiso _ hv
      rw [hp.scale,partialPoint_scale hay,he]
    · intro he
      rw [hp.scale,he,scale] at hv
      have h := hcy (mul_right_cancel₀ hj (hv.trans (one_mul _).symm))
      rw [h,one_smul]

end NcCubic.Paper.Integrals
