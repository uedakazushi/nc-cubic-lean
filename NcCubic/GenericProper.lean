/- Eliminate the parameters by transcendence degree.  A nonempty
principal open with a scalar-invariant property admits a homogeneous
principal open with the same property. -/
module
public import NcCubic.GenericParameters
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open MvPolynomial
open Family (Coeff CoefficientRing coefficients)
attribute [local instance] Family.coeffFintype

theorem relation_of_size {A B : Type} [Fintype A] [Fintype B]
    (h : Fintype.card A < Fintype.card B) (f : B → MvPolynomial A ℂ) :
    ∃ D : MvPolynomial B ℂ, D ≠ 0 ∧ ∀ x : A → ℂ, eval (fun i => eval x (f i)) D = 0 := by
  have hker : ¬ Function.Injective (aeval (R := ℂ) f) := by
    intro hi
    have hl := trdeg_le_of_injective _ hi
    rw [MvPolynomial.trdeg_of_isDomain,MvPolynomial.trdeg_of_isDomain] at hl
    exact (not_le_of_gt (by simpa using h)) hl
  rw [Function.Injective] at hker
  push Not at hker
  obtain ⟨p,q,hpq,hn⟩ := hker
  refine ⟨p-q,sub_ne_zero.mpr hn,fun x => ?_⟩
  have hx := congrArg (aeval (R := ℂ) x) hpq
  rw [comp_aeval_apply,comp_aeval_apply,aeval_eq_eval,aeval_eq_eval] at hx
  simpa only [aeval_eq_eval, map_sub,sub_eq_zero] using hx

variable {m N : ℕ}

theorem proper (hn : N = m+6) : ∃ D : CoefficientRing N, D ≠ 0 ∧
    ∀ F : CubicPolynomial N, F.IsHomogeneous 3 → Incidence F m → eval (coefficients F) D = 0 := by
  let e : Fin N ≃ BlockIndex 2 m := Fintype.equivOfCardEq (by simp [BlockIndex]; omega)
  choose Q hQ he using fun (p : Six → Fin N) (w : Fin m → Fin N) =>
    relation_of_size (free_smaller p hn) (coefficients (model p w e))
  refine ⟨∏ p, ∏ w, Q p w, Finset.prod_ne_zero_iff.mpr (fun p _ =>
    Finset.prod_ne_zero_iff.mpr (fun w _ => hQ p w)), ?_⟩
  intro F hF h
  obtain ⟨p,w,x,hx⟩ := parametrize e hF h
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
  rw [← funext hx]
  exact he p w x

variable {σ : Type} {D : MvPolynomial σ ℂ}

theorem nonzero_component (hD : D ≠ 0) :
    ∃ i ∈ Finset.range (D.totalDegree+1), homogeneousComponent i D ≠ 0 := by
  by_contra! h
  exact hD ((sum_homogeneousComponent D).symm.trans (Finset.sum_eq_zero h))

theorem some_scale {i : ℕ} (hi : i ∈ Finset.range (D.totalDegree+1))
    (x : σ → ℂ) (hx : eval x (homogeneousComponent i D) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ eval (c • x) D ≠ 0 := by
  let a (j : ℕ) := eval x (homogeneousComponent j D)
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (D.totalDegree+1), Polynomial.C (a j) * Polynomial.X^j
  have he (c : ℂ) : p.eval c = eval (c • x) D := by
    conv_rhs => rw [← sum_homogeneousComponent D]
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,map_sum,a,Log.homogeneous_eval (homogeneousComponent_isHomogeneous _ _),mul_comm]
  by_contra! h
  have hz : p * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro c
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero,he]
    by_cases hc : c = 0
    · rw [hc,mul_zero]
    · rw [h c hc,zero_mul]
  have hp := (mul_eq_zero.mp hz).resolve_right Polynomial.X_ne_zero
  have hcoeff : p.coeff i = a i := by
    simp [p,hi]
  exact hx (hcoeff.symm.trans (by simp [hp]))

end NcCubic.Paper.Generic
