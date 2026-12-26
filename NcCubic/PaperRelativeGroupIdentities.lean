/- Relations needed on the mixed-coordinate principal opens. -/
module
public import NcCubic.PaperRelativeGroupPoints
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family MvPolynomial
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
variable {x : Tuple N A} (h : IsPoint x)

private theorem eval_mixed (y : Tuple N A) (i j : Entry N) :
    aeval y (mixed (X : Tuple N (Poly N)) i j) = mixed y i j := aeval_X _ _

private theorem eval_third (y : Tuple N A) (b : Bool) (i j k : Entry N) :
    aeval y (third (X : Tuple N (Poly N)) b i j k) = third y b i j k := aeval_X _ _

include h

theorem IsPoint.rankOne (i j a b : Entry N) :
    mixed x a j * mixed x i b = mixed x i j * mixed x a b := by
  have e := h.identity (mixed X a j * mixed X i b) (mixed X i j * mixed X a b)
  simp only [map_mul,eval_mixed] at e
  apply e
  intro B _ _ g
  simp only [mixed_raw]
  ring

theorem IsPoint.leftThird (i j a b c : Entry N) :
    third x true a b c * mixed x i j ^ 3 =
      third x true i i i * mixed x a j * mixed x b j * mixed x c j := by
  have e := h.identity (third X true a b c * mixed X i j ^ 3)
    (third X true i i i * mixed X a j * mixed X b j * mixed X c j)
  simp only [map_mul,map_pow,eval_mixed,eval_third] at e
  apply e
  intro B _ _ g
  simp only [mixed_raw,third_raw]
  ring

theorem IsPoint.rightThird (i j a b c : Entry N) :
    third x false a b c * mixed x i j ^ 3 =
      third x false j j j * mixed x i a * mixed x i b * mixed x i c := by
  have e := h.identity (third X false a b c * mixed X i j ^ 3)
    (third X false j j j * mixed X i a * mixed X i b * mixed X i c)
  simp only [map_mul,map_pow,eval_mixed,eval_third] at e
  apply e
  intro B _ _ g
  simp only [mixed_raw,third_raw]
  ring

theorem IsPoint.cube (i j : Entry N) :
    third x true i i i * third x false j j j = mixed x i j ^ 3 := by
  have e := h.identity (third X true i i i * third X false j j j) (mixed X i j ^ 3)
  simp only [map_mul,map_pow,eval_mixed,eval_third] at e
  apply e
  intro B _ _ g
  rw [mixed_raw,third_raw,third_raw,← one_mul ((_ * _) ^ 3),
    ← show weight g true * weight g false = 1 from Units.inv_mul _]
  ring

theorem IsPoint.trace (a c : Fin N) :
    ∑ b, mixed x (a,b) (c,b) = if a = c then 1 else 0 := by
  have e := h.identity (∑ b, mixed X (a,b) (c,b)) (if a = c then 1 else 0)
  simp only [map_sum,eval_mixed,apply_ite (aeval _),map_one,map_zero] at e
  apply e
  intro B _ _ g
  have he := congrArg (fun M : Matrix (Fin N) (Fin N) B => M a c) g.1.val_inv
  simp only [Matrix.mul_apply,Matrix.one_apply] at he
  exact he

theorem IsPoint.trace' (a c : Fin N) :
    ∑ b, mixed x (b,c) (b,a) = if a = c then 1 else 0 := by
  have e := h.identity (∑ b, mixed X (b,c) (b,a)) (if a = c then 1 else 0)
  simp only [map_sum,eval_mixed,apply_ite (aeval _),map_one,map_zero] at e
  apply e
  intro B _ _ g
  have he := congrArg (fun M : Matrix (Fin N) (Fin N) B => M a c) g.1.inv_val
  simp only [Matrix.mul_apply,Matrix.one_apply] at he
  simp only [mixed_raw,mul_comm]
  exact he

theorem IsPoint.unit_chart [IsLocalRing A] (hN : 0 < N) :
    ∃ i j, IsUnit (mixed x i j) := by
  let a : Fin N := ⟨0,hN⟩
  obtain ⟨b,_,hb⟩ := IsLocalRing.exists_of_isUnit_sum
    (show IsUnit (∑ b, mixed x (a,b) (a,b)) by simp [h.trace a a])
  exact ⟨_,_,hb⟩

end NcCubic.Paper.RelativeGroup
