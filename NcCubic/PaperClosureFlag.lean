/- A complete coordinate flag in the source of an analytic immersion
gives strict inclusions of prime ideals in the ambient polynomial ring.
This bounds the codimension of its Zariski closure. -/
module
public import NcCubic.PaperClosureGerm
public import NcCubic.PaperClosureDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Filter Topology
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι]

def mask (I : Finset ι) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi (fun i => if i ∈ I then ContinuousLinearMap.proj i else 0)

omit [Fintype ι] in
theorem mask_apply (I : Finset ι) (t : ι → ℂ) (i : ι) :
    mask I t i = if i ∈ I then t i else 0 := by
  by_cases hi : i ∈ I <;> simp [mask,hi]

omit [Fintype ι] in
theorem mask_tendsto (I : Finset ι) : Tendsto (mask I) (𝓝 0) (𝓝 0) :=
  by simpa using (mask I).continuous.tendsto 0

omit [Fintype ι] in
theorem coordinate_nonzero (i : ι) : ¬ (∀ᶠ t : ι → ℂ in 𝓝 0, t i = 0) := by
  intro h
  let p := (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
  have he : ⇑p =ᶠ[𝓝 0] Function.const _ (0:ℂ) := h
  have hz : fderiv ℂ p 0 = 0 := he.fderiv_eq.trans (congrFun (fderiv_const _) 0)
  rw [p.hasFDerivAt.fderiv] at hz
  have hm := DFunLike.congr_fun hz (Pi.single i 1)
  simp [p] at hm

omit [Fintype σ] in
theorem flag_strict {γ : (ι → ℂ) → σ → ℂ} {p : ι → RingOf σ}
    (hp : ∀ i, ∀ᶠ t in 𝓝 0, eval (γ t) (p i) = t i) (I : Finset ι) (i : ι) (hi : i ∉ I) :
    germ (γ ∘ mask (insert i I)) < germ (γ ∘ mask I) := by
  apply lt_of_le_not_ge
  · intro q hq
    have he (t : ι → ℂ) : mask (insert i I) (mask I t) = mask I t := by
      funext j
      by_cases hj : j ∈ I <;> simp [mask_apply,hj]
    rw [mem_germ] at hq ⊢
    filter_upwards [(mask_tendsto I).eventually hq] with t ht
    simpa only [Function.comp_apply,he] using ht
  · intro hle
    have hm : p i ∈ germ (γ ∘ mask I) := by
      rw [mem_germ]
      filter_upwards [(mask_tendsto I).eventually (hp i)] with t ht
      exact ht.trans (by simp [mask_apply,hi])
    apply coordinate_nonzero i
    let J := insert i I
    filter_upwards [mem_germ.mp (hle hm),(mask_tendsto J).eventually (hp i)] with t ht ht'
    exact ((show mask J t i = t i by simp [J,mask_apply]).symm.trans ht'.symm).trans ht

theorem flag_height {γ : (ι → ℂ) → σ → ℂ} (hγ : AnalyticAt ℂ γ 0) {p : ι → RingOf σ}
    (hp : ∀ i, ∀ᶠ t in 𝓝 0, eval (γ t) (p i) = t i) (I : Finset ι) :
    (germ (γ ∘ mask I)).height + I.card ≤ (Nat.card σ : ℕ∞) := by
  have hprime (J : Finset ι) : (germ (γ ∘ mask J)).IsPrime :=
    germ_prime ((show AnalyticAt ℂ γ (mask J 0) by simpa using hγ).comp ((mask J).analyticAt 0))
  induction I using Finset.induction_on with
  | empty =>
    have := hprime ∅
    have he := Ideal.height_le_ringKrullDim_of_isPrime (I := germ (γ ∘ mask ∅))
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial] at he
    rw [Finset.card_empty,Nat.cast_zero,add_zero]
    apply WithBot.coe_le_coe.mp
    simpa using he
  | @insert i I hi ih =>
    have := hprime I
    have := hprime (insert i I)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm _ (1 : ℕ∞),← add_assoc]
    exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime (flag_strict hp I i hi)) _).trans ih

omit [DecidableEq ι] in
theorem ideal_of_chart {γ : (ι → ℂ) → σ → ℂ} (hγ : AnalyticAt ℂ γ 0) {p : ι → RingOf σ}
    (hp : ∀ i, ∀ᶠ t in 𝓝 0, eval (γ t) (p i) = t i)
    {I : Ideal (RingOf σ)} (hI : I.IsPrime) (hsub : I ≤ germ γ)
    (hd : I.height + Fintype.card ι = (Nat.card σ : ℕ∞)) :
    I = germ γ := by
  classical
  have := germ_prime hγ
  have he := flag_height hγ hp Finset.univ
  have hu : γ ∘ mask Finset.univ = γ := by
    funext t
    exact congrArg γ (by funext i; simp [mask_apply])
  rw [hu,Finset.card_univ,← hd] at he
  exact I.eq_of_le_of_height_le hsub ((ENat.add_le_add_iff_right (by simp)).mp he)

end NcCubic.Paper.Closure
