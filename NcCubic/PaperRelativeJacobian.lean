/- A polynomial parametrization with independent linear terms gives an
injection of a polynomial algebra.  The proof differentiates its kernel
and uses characteristic zero, without assuming an inverse parametrization. -/
module
public import NcCubic.PolynomialCoordinates
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Matrix
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem jacobian_independent (q : σ → MvPolynomial σ ℂ)
    (h0 : ∀ i, eval 0 (q i) = 0)
    (h1 : ∀ i j, eval 0 (pderiv i (q j)) = (1 : Matrix σ σ ℂ) i j) :
    Function.Injective (aeval (R := ℂ) q) := by
  let M := Matrix.of fun i j => pderiv i (q j)
  have hd : M.det ≠ 0 := by
    have h : (eval (0 : σ → ℂ)).mapMatrix M = 1 := Matrix.ext h1
    intro he
    have hh := congrArg (eval (0 : σ → ℂ)) he
    rw [RingHom.map_det,h,det_one,map_zero] at hh
    exact one_ne_zero hh
  have hp (p : MvPolynomial σ ℂ) (h : aeval q p = 0) (i : σ) :
      aeval q (pderiv i p) = 0 := by
    let v (j : σ) := aeval q (pderiv j p)
    have hv : M *ᵥ v = 0 := by
      funext j
      change ∑ a, pderiv j (q a) * aeval q (pderiv a p) = 0
      simp_rw [mul_comm (pderiv j (q _))]
      rw [← pderiv_aeval,h,map_zero]
    by_contra hne
    exact hd (det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := i) hv
      (mem_nonZeroDivisors_of_ne_zero hne))
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  apply MvPolynomial.ext
  intro d
  change p.coeff d = 0
  induction d using Finsupp.induction₂ generalizing p with
  | zero =>
    have he := congrArg (aeval (0 : σ → ℂ)) h
    rw [comp_aeval_apply,show (fun i => aeval (0 : σ → ℂ) (q i)) = 0 from
      funext (fun i => by rw [aeval_eq_eval,h0]; rfl),aeval_eq_eval,eval_zero,map_zero] at he
    exact he
  | add_single i n d _ hn ih =>
    clear hn
    induction n generalizing p with
    | zero => simpa using ih p h
    | succ n ih' =>
      have he := ih' _ (hp p h i)
      rw [coeff_pderiv] at he
      rw [Finsupp.single_add,← add_assoc]
      exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero ((d + Finsupp.single i n) i))

end NcCubic.Paper.Relative
