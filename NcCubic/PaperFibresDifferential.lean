/- Holomorphic rank calculations on the weighted-projective charts. -/
module
public import NcCubic.PaperFibresChart
public import NcCubic.PaperFibresCone
public import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial
variable {k m K M : ℕ} {I : Type}

theorem analyticAt_eval (p : Poly k m) (x : Space k m) :
    AnalyticAt ℂ (fun y => eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : Space k m →L[ℂ] ℂ).analyticAt x)

theorem analyticAt_values (p : Base k m → Poly K M) (x : Space K M) :
    AnalyticAt ℂ (values p) x :=
  AnalyticAt.pi (fun i => analyticAt_eval (p i) x)

theorem line_hasDerivAt (x v : Space k m) :
    HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x

theorem fderiv_eval (p : Poly k m) (x v : Space k m) :
    fderiv ℂ (fun y => eval y p) x v = differential p x v :=
  ((analyticAt_eval p x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_hasDerivAt x v) (by simp)).unique (hasDerivAt_line p x v)

theorem fderiv_values (p : Base k m → Poly K M) (x v : Space K M) :
    fderiv ℂ (values p) x v = dvalues p x v := by
  funext i
  have hh := (analyticAt_values p x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_hasDerivAt x v) (by simp)
  exact ((ContinuousLinearMap.proj i : Values k m →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
    0 hh).unique (hasDerivAt_line (p i) x v)

namespace Chart
variable (C : Chart k m I)

def dRatios (z : Values k m) : Values k m →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi (fun i => (z C.pivot ^ C.d i)⁻¹ •
    (LinearMap.proj (C.slot i) -
      ((C.d i : ℂ) * z (C.slot i) / z C.pivot) • LinearMap.proj C.pivot))

theorem dRatios_apply (z v : Values k m) (i : I) :
    C.dRatios z v i = (z C.pivot ^ C.d i)⁻¹ *
      (v (C.slot i) - ((C.d i : ℂ) * z (C.slot i) / z C.pivot) * v C.pivot) := rfl

theorem dRatios_surjective {z : Values k m} (h : z C.pivot ≠ 0) :
    Function.Surjective (C.dRatios z) := by
  intro y
  refine ⟨cons 0 (fun i => z C.pivot ^ C.d i * y i) ∘ C.e.symm,?_⟩
  funext i
  rw [C.dRatios_apply]
  have hn := pow_ne_zero (C.d i) h
  simp [pivot,slot,cons]
  exact inv_mul_cancel_left₀ hn _

def dAffine (p : Base k m → Poly K M) (x : Space K M) :=
  (C.dRatios (values p x)).comp (dvalues p x)

theorem dAffine_radial {p : Base k m → Poly K M} (hp : Graded p)
    (x : Space K M) (h : eval x (p C.pivot) ≠ 0) : C.dAffine p x x = 0 := by
  funext i
  simp only [dAffine,LinearMap.comp_apply,dRatios_apply,values,dvalues_apply,
    differential_euler (hp _),weight_pivot,weight_slot,Pi.zero_apply,Nat.cast_mul]
  rw [div_mul_eq_mul_div, ← mul_assoc _ (C.w : ℂ), mul_div_cancel_right₀ _ h]
  ring

private theorem quotient_rule (a b c d : ℂ) (n : ℕ) (hb : b ≠ 0) :
    (c * b ^ n - a * (n * b ^ (n-1) * d)) / (b ^ n)^2 =
      (b ^ n)⁻¹ * (c - ((n : ℂ)*a/b)*d) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    field_simp

variable [Fintype I]

theorem analyticAt_affine (p : Base k m → Poly K M) (x : Space K M)
    (h : eval x (p C.pivot) ≠ 0) : AnalyticAt ℂ (C.affine p) x :=
  AnalyticAt.pi (fun i => (analyticAt_eval (p (C.slot i)) x).div
    ((analyticAt_eval (p C.pivot) x).pow (C.d i)) (pow_ne_zero _ h))

/-- The dehomogenized differential acts on homogeneous-coordinate lifts
by the usual quotient rule. -/
theorem fderiv_affine (p : Base k m → Poly K M) (x v : Space K M)
    (h : eval x (p C.pivot) ≠ 0) : fderiv ℂ (C.affine p) x v = C.dAffine p x v := by
  funext i
  have hh := (C.analyticAt_affine p x h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_hasDerivAt x v) (by simp)
  have hq := (hasDerivAt_line (p (C.slot i)) x v).div
    ((hasDerivAt_line (p C.pivot) x v).pow (C.d i)) (by simpa using pow_ne_zero (C.d i) h)
  simp only [Pi.pow_apply,line_zero] at hq
  rw [quotient_rule _ _ _ _ _ h] at hq
  exact ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
    0 hh).unique hq

end Chart
end NcCubic.Paper.Fibres
