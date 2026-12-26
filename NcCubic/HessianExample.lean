/- The explicit cubic fourfold of A-v66 with reducible Hessian. -/
module
public import NcCubic.HessianProjector
public import NcCubic.PaperFermatEquation
public import NcCubic.Geometry.CanonicalHypersurface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianExample
open MvPolynomial Matrix
set_option maxHeartbeats 1500000

abbrev R := CubicPolynomial 6

def linear : R := X 2 + X 3 + X 4 + X 5
def form : R := Fermat.cubic 6 - linear ^ 3
def tail : CubicPolynomial 4 := Fermat.cubic 4 - (∑ i : Fin 4, X i) ^ 3
def weight (i : Fin 6) : ℂ := if i = 0 ∨ i = 1 then 0 else 1

theorem explicit :
    form = X 0 ^ 3 + X 1 ^ 3 + rename (Fin.natAdd 2) tail := by
  simp [form,tail,linear,Fermat.cubic,Fin.sum_univ_succ]
  ring

theorem homogeneous : form.IsHomogeneous 3 := by
  have h : linear.IsHomogeneous 1 :=
    (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add
      (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
  exact (Fermat.homogeneous 6).sub (h.pow 3)

theorem tail_homogeneous : tail.IsHomogeneous 3 :=
  (Fermat.homogeneous 4).sub ((IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X _ _).pow 3)

theorem dlinear (i : Fin 6) : pderiv i linear = C (weight i) := by
  fin_cases i <;> norm_num [linear,weight,pderiv_X,Pi.single_apply]

theorem dform (i : Fin 6) :
    pderiv i form = 3 * X i ^ 2 - 3 * linear ^ 2 * C (weight i) := by
  rw [form,map_sub,Fermat.derivative,Derivation.leibniz_pow,dlinear]
  norm_num [smul_eq_mul,mul_assoc]

theorem ddform (i j : Fin 6) :
    pderiv i (pderiv j form) =
      6 * ((if i = j then X i else 0) - linear * C (weight i) * C (weight j)) := by
  rw [dform]
  have h3 : pderiv i (3 : R) = 0 := by
    simpa using (pderiv i : Derivation ℂ R R).map_natCast 3
  by_cases h : i = j
  · subst j
    simp [h3,Derivation.leibniz_pow,pderiv_X,dlinear,smul_eq_mul]
    ring
  · simp [h3,Derivation.leibniz_pow,pderiv_X,dlinear,smul_eq_mul,h,Ne.symm h]
    ring

theorem signs (v : Fin 4 → ℂ) (s : ℂ) (hs : s = ∑ i, v i)
    (hv : ∀ i, v i ^ 2 = s ^ 2) : v = 0 := by
  have hz : s = 0 := by
    by_contra h
    let w (i : Fin 4) := v i / s
    have he (i) : w i = 1 ∨ w i = -1 := by
      apply sq_eq_one_iff.mp
      unfold w
      rw [div_pow,hv,div_self (pow_ne_zero _ h)]
    have hw : ∑ i, w i = 1 := by rw [show (∑ i, w i) = _ from (Finset.sum_div ..).symm,← hs,div_self h]
    simp only [Fin.sum_univ_succ] at hw
    rcases he 0 with h0|h0 <;> rcases he 1 with h1|h1 <;> rcases he 2 with h2|h2 <;>
      rcases he 3 with h3|h3 <;> norm_num [h0,h1,h2,h3] at hw
  funext i
  exact sq_eq_zero_iff.mp ((hv i).trans (by simp [hz]))

theorem tail_isolated : HasIsolatedGradientZero tail := by
  intro v hv
  apply signs v _ rfl
  intro i
  have hsum : pderiv i (∑ j : Fin 4, (X j : CubicPolynomial 4)) = 1 := by
    simp [pderiv_X,Pi.single_apply]
  have hi := hv i
  rw [tail,map_sub,Fermat.derivative,Derivation.leibniz_pow,hsum] at hi
  norm_num [smul_eq_mul] at hi
  linear_combination hi / 3

theorem isolated : HasIsolatedGradientZero form := by
  intro v hv
  have he (i : Fin 6) : v i ^ 2 = eval v linear ^ 2 * weight i := by
    have h := hv i
    rw [dform] at h
    simp only [map_sub,map_mul,map_ofNat,map_pow,eval_X,eval_C] at h
    linear_combination h / 3
  have h := signs (v ∘ Fin.natAdd 2) (eval v linear)
    (by simp [linear,Fin.sum_univ_succ]; ring)
    (by
      intro i
      change v (Fin.natAdd 2 i) ^ 2 = _
      rw [he,weight,ite_eq_right (by fin_cases i <;> decide),mul_one])
  funext i
  have hx (j : Fin 6) (hj : j = 0 ∨ j = 1) : v j = 0 := by
    apply sq_eq_zero_iff.mp
    rw [he,weight,ite_eq_left hj,mul_zero]
  fin_cases i
  · exact hx 0 (Or.inl rfl)
  · exact hx 1 (Or.inr rfl)
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

end NcCubic.Paper.HessianExample
