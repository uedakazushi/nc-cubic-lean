/- The inverse two-form on fixed affine levels. The sign convention is
ω(π♯α,v) = α(v), with π♯ acting in the first slot of the bracket. -/
module
public import NcCubic.PaperIntegralsTangent
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module Matrix
variable {k m : ℕ}

abbrev Two (k m : ℕ) := Space k m [⋀^Fin 2]→L[ℂ] ℂ

def areaAlg (m : ℕ) (s : Fin k) (i : Fin 3) : Space k m [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun j => LinearMap.proj (.inl (s, ![i+2,i+1] j)))

theorem areaAlg_apply (s : Fin k) (i : Fin 3) (v : Fin 2 → Space k m) :
    areaAlg m s i v =
    v 0 (.inl (s,i+2)) * v 1 (.inl (s,i+1)) - v 0 (.inl (s,i+1)) * v 1 (.inl (s,i+2)) := by
  change (Matrix.of fun l j => v l (.inl (s, ![i+2,i+1] j))).det = _
  rw [Matrix.det_fin_two]
  rfl

def area (m : ℕ) (s : Fin k) (i : Fin 3) : Two k m :=
  { areaAlg m s i with
    cont := by
      change Continuous (fun v => areaAlg m s i v)
      simp only [areaAlg_apply]
      fun_prop }

theorem area_apply (s : Fin k) (i : Fin 3) (v : Fin 2 → Space k m) :
    area m s i v = (block (v 1) s ⨯₃ block (v 0) s) i := by
  change areaAlg m s i v = _
  rw [areaAlg_apply,cross_apply]
  fin_cases i <;> simp [block] <;> ring

def factor (F : Poly k m) (s : Fin k) (i : Fin 3) (x : Space k m) := (grad F x s i)⁻¹

def summand (F : Poly k m) (s : Fin k) (i : Fin 3) (x : Space k m) : Two k m :=
  factor F s i x • area m s i

def twoForm (F : Poly k m) (j : Fin k → Fin 3) (x : Space k m) : Two k m :=
  ∑ s, summand F s (j s) x

def Valid (F : Poly k m) (j : Fin k → Fin 3) (x : Space k m) : Prop :=
  ∀ s, grad F x s (j s) ≠ 0

theorem exists_valid {F : Poly k m} {x : Space k m} (hr : RegularAt F x) :
    ∃ j, Valid F j x := by
  choose j hj using fun s => Function.ne_iff.mp (hr.1 s)
  exact ⟨j,hj⟩

theorem Valid.eventually {F : Poly k m} {j : Fin k → Fin 3} {x : Space k m}
    (h : Valid F j x) : ∀ᶠ y in 𝓝 x, Valid F j y := by
  apply eventually_all.mpr
  intro s
  let p : Poly k m := pderiv (.inl (s,j s)) F
  have hp : eval x p ≠ 0 := h s
  exact (analyticAt_eval p x).continuousAt.eventually_ne hp

theorem factor_analytic {F : Poly k m} {s : Fin k} {i : Fin 3} {x : Space k m}
    (h : grad F x s i ≠ 0) : AnalyticAt ℂ (factor F s i) x := by
  let p : Poly k m := pderiv (.inl (s,i)) F
  have hp : eval x p ≠ 0 := h
  exact (analyticAt_eval p x).inv hp

theorem summand_analytic {F : Poly k m} {s : Fin k} {i : Fin 3} {x : Space k m}
    (h : grad F x s i ≠ 0) : AnalyticAt ℂ (summand F s i) x :=
  (factor_analytic h).smul (analyticAt_const (v := area m s i))

theorem twoForm_analytic {F : Poly k m} {j : Fin k → Fin 3} {x : Space k m}
    (h : Valid F j x) : AnalyticAt ℂ (twoForm F j) x :=
  Finset.univ.analyticAt_fun_sum fun s _ => summand_analytic (h s)

theorem twoForm_apply (F : Poly k m) (j : Fin k → Fin 3) (x u v : Space k m) :
    twoForm F j x ![u,v] = ∑ s, (grad F x s (j s))⁻¹ * (block v s ⨯₃ block u s) (j s) := by
  simp only [twoForm,ContinuousAlternatingMap.sum_apply,summand,
    ContinuousAlternatingMap.smul_apply,factor,smul_eq_mul,area_apply,Matrix.cons_val]

theorem inverse_cone {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {j : Fin k → Fin 3} {x : Space k m} (h : Valid F j x)
    (φ : Dual ℂ (Space k m)) (v : Vertical f x) :
    twoForm F j x ![sharp m (grad F x) φ,v.val] = φ v.val := by
  obtain ⟨u,rfl⟩ := (dotProductEquiv ℂ _).surjective φ
  obtain ⟨hc,hg⟩ := (dvalues_zero_iff hsum x v.val).mp v.property
  have he : v.val = extend (block v.val) := by
    funext l
    cases l with
    | inl => rfl
    | inr i => exact hc i
  have hdot : form u v.val = ∑ s, block u s ⬝ᵥ block v.val s :=
    (congrArg (form u) he).trans (form_extend _ _)
  rw [twoForm_apply,sharp_form,hdot]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (grad F x s (j s))⁻¹ * (block v.val s ⨯₃ (grad F x s ⨯₃ block u s)) (j s) = _
  rw [cross_cross_eq_smul_sub_smul',hg s,zero_smul,sub_zero,Pi.smul_apply,smul_eq_mul,
    dotProduct_comm,mul_comm _ (grad F x s (j s)),inv_mul_cancel_left₀ (h s)]

end NcCubic.Paper.Integrals
