/- A global relative bivector consists of skew biderivations on the
standard affine cover satisfying the transition rule for ratios on
each double intersection. -/
module
public import NcCubic.PaperFamilyBiderivation
public import NcCubic.PaperFamilyTestJacobi
public import NcCubic.PaperFamilySections
public import NcCubic.PaperFamilyUniqueness
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial Equation JacobiEquations
universe u
variable {N : ℕ} {A : Type u} [CommRing A] {F : Equation N A}

namespace Biderivation
variable {i : Fin N} (B : Biderivation F i)

def output (a b c : Fin N) :=
  F.chart i (X a) * B.entry b c - F.chart i (X b) * B.entry a c +
  F.chart i (X c) * B.entry a b

theorem output_self (a b : Fin N) : B.output i a b = B.entry a b := by
  rw [output,F.chart_self,B.entry_vanish,B.entry_vanish,one_mul,mul_zero,mul_zero,sub_zero,add_zero]

theorem output_alternating : Alternating B.output := by
  constructor <;> intro a b c
  · rw [output,output,B.entry_skew a b]
    ring
  · rw [output,output,B.entry_skew b c]
    ring

theorem output_wedge (j a b c : Fin N) :
    F.chart i (X j) * B.output a b c =
      F.chart i (X a) * B.output j b c - F.chart i (X b) * B.output j a c +
      F.chart i (X c) * B.output j a b := by
  simp only [output]
  ring

theorem output_tangent (a b : Fin N) :
    ∑ k, F.chart i (pderiv k F.form) * B.output k a b = 0 := by
  have ht (j : Fin N) : ∑ k, F.chart i (pderiv k F.form) * B.entry k j = 0 := by
    have h : ∑ k, F.chart i (pderiv k F.form) * B.entry k j =
        -direction (F.chart i) (B.entry j) F.form := by
      simp only [direction,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [B.entry_skew j k]; ring
    rw [h,B.tangent,neg_zero]
  have he : ∑ k, F.chart i (X k) * F.chart i (pderiv k F.form) = 0 := by
    simp only [← map_mul,← map_sum,F.homogeneous.sum_X_mul_pderiv,map_nsmul,F.chart_form,nsmul_zero]
  calc
    _ = (∑ k, F.chart i (X k) * F.chart i (pderiv k F.form)) * B.entry a b -
        F.chart i (X a) * (∑ k, F.chart i (pderiv k F.form) * B.entry k b) +
        F.chart i (X b) * (∑ k, F.chart i (pderiv k F.form) * B.entry k a) := by
      simp only [output,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by rw [he,ht,ht,zero_mul,mul_zero,mul_zero,sub_zero,add_zero]

end Biderivation

/-- The usual quotient rule for the ratios x_a/x_j and x_b/x_j,
cleared of the invertible denominator on the double intersection. -/
def Compatible (B : ∀ i, Biderivation F i) : Prop :=
  ∀ {R : Type u} [CommRing R] (r : Form N A →+* R) (hr : r F.form = 0)
    (i j a b : Fin N) (z w : Rˣ) (hz : r (X i) = z) (hw : r (X j) = w),
    (z : R)^3 * readChart r hr i z hz ((B i).output j a b) =
      (w : R)^3 * readChart r hr j w hw ((B j).entry a b)

structure Bivector (F : Equation N A) where
  bracket : ∀ i, Biderivation F i
  overlap : Compatible bracket

namespace Bivector

def Poisson (B : Bivector F) : Prop := ∀ i, (B.bracket i).Poisson

@[ext] theorem ext {B D : Bivector F}
    (h : ∀ i a b, (B.bracket i).entry a b = (D.bracket i).entry a b) : B = D := by
  have he : B.bracket = D.bracket := funext fun i => Biderivation.ext (h i)
  cases B
  cases D
  congr

theorem glues (B : Bivector F) (a b c : Fin N) :
    F.Glues 3 (fun i => (B.bracket i).output a b c) := by
  intro R _ r hr i j z w hz hw
  let e := readChart r hr i z hz
  let f := readChart r hr j w hw
  have he (l : Fin N) : ↑z * e (F.chart i (X l)) = r (X l) := readChart_X r hr i z hz l
  have hf (l : Fin N) : ↑w * f (F.chart j (X l)) = r (X l) := readChart_X r hr j w hw l
  have ho (l m : Fin N) : (z : R)^3 * e ((B.bracket i).output j l m) =
      (w : R)^3 * f ((B.bracket j).entry l m) :=
    B.overlap r hr i j l m z w hz hw
  have h1 : ↑w * e ((B.bracket i).output a b c) =
      r (X a) * e ((B.bracket i).output j b c) - r (X b) * e ((B.bracket i).output j a c) +
      r (X c) * e ((B.bracket i).output j a b) := by
    rw [← hw,← he,← he,← he,← he]
    simp only [mul_assoc,← mul_sub,← mul_add,← map_mul,← map_sub,← map_add,
      (B.bracket i).output_wedge j a b c]
  have h2 : ↑w * f ((B.bracket j).output a b c) =
      r (X a) * f ((B.bracket j).entry b c) - r (X b) * f ((B.bracket j).entry a c) +
      r (X c) * f ((B.bracket j).entry a b) := by
    rw [← hf,← hf,← hf]
    simp only [Biderivation.output,map_add,map_sub,map_mul]
    ring
  apply w.isUnit.mul_left_cancel
  change ↑w * ((z : R)^3 * e _) = ↑w * ((w : R)^3 * f _)
  rw [mul_left_comm,mul_left_comm (w : R),h1,h2]
  simp only [mul_add,mul_sub,mul_left_comm ((z : R)^3) (r _),ho,
    mul_left_comm ((w : R)^3) (r _)]

end Bivector
end NcCubic.Paper.Family
