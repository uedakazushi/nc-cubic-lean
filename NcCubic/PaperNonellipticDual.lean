/- Dual numbers detect the linear term in a polynomial expansion along
an affine line. The proof uses injectivity of evaluation over ℂ only for
the one-variable polynomial, before the nonreduced specialization. -/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial TrivSqZeroExt

abbrev Dual := DualNumber ℂ

def jet (a b : ℂ) : Dual :=
  inl a + inl b * DualNumber.eps

@[simp] theorem jet_fst (a b : ℂ) : (jet a b).fst = a := by
  simp [jet]

@[simp] theorem jet_snd (a b : ℂ) : (jet a b).snd = b := by
  simp [jet]

@[simp] theorem jet_zero : jet 0 0 = 0 := by simp [jet]

theorem jet_eta (z : Dual) : jet z.fst z.snd = z :=
  TrivSqZeroExt.ext (jet_fst _ _) (jet_snd _ _)

theorem jet_eval {σ : Type*} (p : MvPolynomial σ ℂ) (a b : σ → ℂ) (A B D : ℂ)
    (h : ∀ t : ℂ, aeval (fun i => a i + b i * t) p = A + B * t + D * t ^ 2) :
    aeval (fun i => jet (a i) (b i)) p = jet A B := by
  let f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial Unit ℂ :=
    aeval fun i => C (a i) + C (b i) * X ()
  have hf : f p = C A + C B * X () + C D * X () ^ 2 := by
    apply MvPolynomial.funext
    intro x
    have he : (aeval x).comp f = aeval (fun i => a i + b i * x ()) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [f]
    rw [← aeval_eq_eval, ← AlgHom.comp_apply, he, h]
    simp
  let e : MvPolynomial Unit ℂ →ₐ[ℂ] Dual := aeval (fun _ => DualNumber.eps)
  have he : e.comp f = aeval (fun i => jet (a i) (b i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [e, f, jet, TrivSqZeroExt.algebraMap_eq_inl]
  rw [← he, AlgHom.comp_apply, hf]
  simp [e, jet, pow_two, DualNumber.eps_mul_eps, TrivSqZeroExt.algebraMap_eq_inl]

end NcCubic.Paper.Nonelliptic
