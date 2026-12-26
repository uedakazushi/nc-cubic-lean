/- Scalar-central derivations on a polynomial ring, and determination
by a generically independent system of functions. -/
module

public import NcCubic.JacobiCriterion
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open MvPolynomial Matrix JacobiCriterion

variable {N : ℕ}

theorem derivative (D : CubicPolynomial N → CubicPolynomial N)
    (hc : ∀ r, D (C r) = 0) (ha : ∀ f g, D (f + g) = D f + D g)
    (hm : ∀ f g, D (f * g) = f * D g + g * D f)
    (f : CubicPolynomial N) :
    D f = ∑ j, pderiv j f * D (X j) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [hc]
  | add f g hf hg => simp [ha,hf,hg,add_mul,Finset.sum_add_distrib]
  | mul_X f i hf =>
    rw [hm,hf]
    simp only [pderiv_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      ring
    · simp [pderiv_X,Pi.single_apply,ite_mul,mul_ite]

theorem determined {I : Type} [Fintype I] [DecidableEq I]
    (F : I → CubicPolynomial N) (e : I ↪ Fin N)
    (he : (Matrix.of fun i j => pderiv (e j) (F i)).det ≠ 0)
    (D : CubicPolynomial N → CubicPolynomial N)
    (hd : ∀ f, D f = ∑ j, pderiv j f * D (X j))
    (hf : ∀ i, D (F i) = 0)
    (hz : ∀ j, j ∉ Set.range e → D (X j) = 0) (f : CubicPolynomial N) : D f = 0 := by
  have hv : (fun j => D (X (e j))) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero he
    funext i
    exact (Fintype.sum_of_injective e e.injective _ (fun j => pderiv j (F i) * D (X j))
      (fun j hj => by rw [hz j hj,mul_zero]) (fun _ => rfl)).trans
        ((hd (F i)).symm.trans (hf i))
  have hh (j : Fin N) : D (X j) = 0 := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      exact congrFun hv k
    exact hz j h
  simp [hd f,hh]

variable (B : PolynomialBracket ℂ (Fin N))

def coefficients (i j : Fin N) := B.bracket (X i) (X j)

theorem coefficients_skew (i j : Fin N) : coefficients B j i = -coefficients B i j :=
  B.skew _ _

theorem from_coefficients (f g : CubicPolynomial N) :
    bracketFromCoefficients (coefficients B) f g = B.bracket f g := by
  have he (i : Fin N) :
      B.bracket (X i) g = ∑ j, pderiv j g * coefficients B i j :=
    derivative (B.bracket (X i)) (B.const_right _) (B.add_right _)
      (fun a b => by rw [B.mul_right]; ring) g
  conv_rhs => rw [derivative (fun h => B.bracket h g) (fun r => B.const_left r g)
    (fun h k => B.add_left h k g) (fun h k => B.mul_left h k g) f]
  simp only [bracketFromCoefficients,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end NcCubic.Paper.CIJacobian
