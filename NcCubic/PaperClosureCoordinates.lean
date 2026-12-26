/- Put an analytic immersion in coordinates by projecting linearly onto
its tangent space and applying the holomorphic inverse function theorem.
The parameters are restrictions of affine-linear polynomials. -/
module
public import NcCubic.PaperClosureGerm
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Filter Topology Module Matrix
open scoped Classical
variable {σ : Type} [Fintype σ]

def linearPolynomial (L : Dual ℂ (σ → ℂ)) : RingOf σ :=
  ∑ i, C ((dotProductEquiv ℂ σ).symm L i) * X i

theorem eval_linearPolynomial (L : Dual ℂ (σ → ℂ)) (x : σ → ℂ) :
    eval x (linearPolynomial L) = L x := by
  simp only [linearPolynomial,map_sum,map_mul,eval_C,eval_X]
  exact DFunLike.congr_fun ((dotProductEquiv ℂ σ).apply_symm_apply L) x

theorem linearPolynomial_homogeneous (L : Dual ℂ (σ → ℂ)) :
    (linearPolynomial L).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X ℂ _).C_mul _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem parameter_polynomials {d : ℕ} (hd : finrank ℂ E = d)
    {g : E → σ → ℂ} (hg : AnalyticAt ℂ g 0) (hi : Function.Injective (fderiv ℂ g 0)) :
    ∃ (γ : (Fin d → ℂ) → σ → ℂ) (p : Fin d → RingOf σ),
      AnalyticAt ℂ γ 0 ∧ (∀ i, ∀ᶠ t in 𝓝 0, eval (γ t) (p i) = t i) ∧
      ∀ Q : (σ → ℂ) → Prop, (∀ᶠ t in 𝓝 0, Q (g t)) → ∀ᶠ t in 𝓝 0, Q (γ t) := by
  let := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] (Fin d → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hd])
  obtain ⟨L,hL⟩ := (fderiv ℂ g 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let A := e.toContinuousLinearMap.comp L.toContinuousLinearMap
  let f : E → Fin d → ℂ := fun x => A (g x - g 0)
  have h0 : f 0 = 0 := by simp [f]
  have hf : AnalyticAt ℂ f 0 :=
    (A.analyticAt _).comp (hg.sub (analyticAt_const (v := g 0)))
  have he : A.comp (fderiv ℂ g 0) = e.toContinuousLinearMap := by
    ext1 v
    change e (L (fderiv ℂ g 0 v)) = e v
    exact congrArg e (DFunLike.congr_fun hL v)
  have hd' : HasStrictFDerivAt f e.toContinuousLinearMap 0 := by
    rw [← he]
    exact A.hasStrictFDerivAt.comp 0 (hg.hasStrictFDerivAt.sub_const (g 0))
  let B := hd'.toOpenPartialHomeomorph f
  have hB : ⇑B = f := hd'.toOpenPartialHomeomorph_coe
  have hb : B 0 = 0 := by rw [hB,h0]
  have hs : 0 ∈ B.source := hd'.mem_toOpenPartialHomeomorph_source
  have ht : 0 ∈ B.target := hb ▸ B.map_source hs
  have hbi : B.symm 0 = 0 := (congrArg B.symm hb.symm).trans (B.left_inv hs)
  have han : AnalyticAt ℂ B.symm 0 := by
    refine B.analyticAt_symm (i := e) ht ?_ ?_
    · rw [hbi,hB]
      exact hf
    · rw [hbi,hB]
      exact hd'.hasFDerivAt.fderiv
  let L' (i : Fin d) : Dual ℂ (σ → ℂ) := (LinearMap.proj i).comp A.toLinearMap
  let p (i : Fin d) := linearPolynomial (L' i) - C (L' i (g 0))
  have hp (i : Fin d) (x : E) : eval (g x) (p i) = f x i := by
    rw [show p i = _ from rfl,map_sub,eval_C,eval_linearPolynomial]
    change A (g x) i - A (g 0) i = A (g x - g 0) i
    rw [map_sub]
    rfl
  refine ⟨g ∘ B.symm,p,?_,?_,?_⟩
  · exact (show AnalyticAt ℂ g (B.symm 0) by rw [hbi]; exact hg).comp han
  · intro i
    filter_upwards [B.open_target.eventually_mem ht] with t h
    rw [Function.comp_apply,hp,← hB,B.right_inv h]
  · intro Q h
    have htn := han.continuousAt.tendsto
    rw [hbi] at htn
    exact htn.eventually h

end NcCubic.Paper.Closure
