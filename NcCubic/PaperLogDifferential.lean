/- The differential and logarithmic differentials on a homogeneous cone
evaluated as genuine derivatives along complex affine lines. -/
module
public import NcCubic.TangentRank
public import NcCubic.PaperLogDeterminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open BlockRank MvPolynomial Matrix
variable {k m : ℕ}

theorem differential_apply (p : Poly k m) (x v : Space k m) :
    differential p x v = ∑ i, eval x (pderiv i p) * v i := rfl

theorem differential_add (p q : Poly k m) (x v : Space k m) :
    differential (p+q) x v = differential p x v + differential q x v := by
  simp only [differential_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem differential_mul (p q : Poly k m) (x v : Space k m) :
    differential (p*q) x v = differential p x v * eval x q + eval x p * differential q x v := by
  simp only [differential_apply, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem differential_X (i : BlockIndex k m) (x v : Space k m) :
    differential (X i) x v = v i := by
  simp [differential_apply,pderiv_X,Pi.single_apply]

theorem differential_euler {p : Poly k m} {d : ℕ} (hp : p.IsHomogeneous d) (x : Space k m) :
    differential p x x = d * eval x p := by
  change (fun i => eval x (pderiv i p)) ⬝ᵥ x = _
  rw [dotProduct_comm]
  simpa only [dotProduct, map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] using
    congrArg (eval x) hp.sum_X_mul_pderiv

def line (p : Poly k m) (x v : Space k m) : ℂ → ℂ := fun t => eval (x + t • v) p

@[simp] theorem line_zero (p : Poly k m) (x v : Space k m) : line p x v 0 = eval x p := by
  simp [line]

theorem hasDerivAt_line (p : Poly k m) (x v : Space k m) :
    HasDerivAt (line p x v) (differential p x v) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show line (C c) x v = fun _ => c by funext t; simp [line]]
    simpa [differential_apply] using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq =>
    rw [differential_add]
    rw [show line (p+q) x v = line p x v + line q x v by funext t; simp [line]]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : HasDerivAt (line (X i) x v) (v i) 0 := by
      rw [show line (X i) x v = fun t => x i + t * v i by funext t; simp [line]]
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (x i)
    rw [differential_mul,differential_X]
    rw [show line (p * X i) x v = line p x v * line (X i) x v by funext t; simp [line]]
    simpa only [line_zero] using hp.mul hi

/-- Evaluate dlog(p/qᵈ) on a tangent vector, without choosing a branch of log. -/
def dlog (p q : Poly k m) (d : ℕ) (x v : Space k m) :=
  logDeriv (fun t => line p x v t / line q x v t ^ d) 0

theorem dlog_apply (p q : Poly k m) (d : ℕ) (x v : Space k m)
    (hp : eval x p ≠ 0) (hq : eval x q ≠ 0) :
    dlog p q d x v =
      differential p x v / eval x p - d * (differential q x v / eval x q) := by
  have hdp := hasDerivAt_line p x v
  have hdq := hasDerivAt_line q x v
  have hq' : line q x v 0 ≠ 0 := by rwa [line_zero]
  rw [dlog, logDeriv_fun_div (f := line p x v) (g := fun t => line q x v t ^ d)
    (0 : ℂ) (by rwa [line_zero]) (pow_ne_zero d hq')
    hdp.differentiableAt (hdq.differentiableAt.pow d),
    logDeriv_fun_pow hdq.differentiableAt d, logDeriv_apply, logDeriv_apply, hdp.deriv,
    hdq.deriv, line_zero, line_zero]

end NcCubic.Paper.Log
