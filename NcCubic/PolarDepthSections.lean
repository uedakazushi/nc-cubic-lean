/- A section and its finite-order gluing equations. Inside the
induction no homogeneity is imposed on the representatives. -/
module
public import NcCubic.PolarDepthFrames
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι}
variable (L : Stage D k) (b : Bool) (a : ι)
set_option maxHeartbeats 550000

structure Writes (l : ℕ) (p : S N) (w : ι → S N) (d : ι → ι → S N) : Prop where
  initial : ∀ i, red F.form (w i) = red F.form (p * L.U (!b) i a)
  error : ∀ i j, L.T b i j * w j - L.s j ^ 2 * w i = F.form ^ l * d i j

def Good (l : ℕ) (p : S N) : Prop := ∀ b a, ∃ w d, L.Writes b a l p w d

theorem written (p : S N) (w : ι → S N)
    (h : ∀ i, red F.form (w i) = red F.form (p * L.U (!b) i a))
    (hg : ∀ i j, red (F.form ^ l) (L.T b i j * w j) = red (F.form ^ l) (L.s j ^ 2 * w i)) :
    ∃ d, L.Writes b a l p w d := by
  have hd (i j : ι) : F.form^l ∣ L.T b i j * w j - L.s j ^ 2 * w i := by
    rw [← zero_iff,map_sub,hg,sub_self]
  choose d he using hd
  exact ⟨d,h,he⟩

theorem start (p : S N) : L.Good 1 p := by
  intro b a
  refine ⟨_,L.written b a p (fun i => p * L.U (!b) i a) (fun _ => rfl) ?_⟩
  intro i j
  have h := L.transport (!b) j i a
  rw [show L.T (!b) j i = L.T b i j by cases b <;> rfl] at h
  erw [pow_one]
  simp only [map_mul]
  unfold coord at h
  linear_combination red F.form p * h

namespace Writes
variable {L b a} {p : S N} {w : ι → S N} {d : ι → ι → S N}
variable (H : L.Writes b a l p w d)
include H

theorem law (i j : ι) :
    red (F.form ^ l) (L.T b i j * w j) = red (F.form ^ l) (L.s j ^ 2 * w i) := by
  rw [← sub_eq_zero,← map_sub,zero_iff,H.error]
  exact dvd_mul_right _ _

theorem cocycle (hl : l < k) (i j m : ι) :
    red F.form (L.T b i j) * red F.form (d j m) =
      red F.form (L.s j ^ 2) * red F.form (d i m) -
        red F.form (L.s m ^ 2) * red F.form (d i j) := by
  have hr := L.T_trans b (show l+1 ≤ k from hl) i j m
  rw [← sub_eq_zero,← map_sub,zero_iff] at hr
  obtain ⟨u,hu⟩ := hr
  rw [pow_succ] at hu
  have h : L.T b i j * d j m - (L.s j ^ 2 * d i m - L.s m ^ 2 * d i j) =
      F.form * (u * w m) := by
    apply mul_left_cancel₀ (pow_ne_zero l D.nonzero)
    linear_combination
      w m * hu - L.T b i j * H.error j m + L.s j ^ 2 * H.error i m - L.s m ^ 2 * H.error i j
  have he := congrArg (red F.form) h
  simp only [map_sub,map_mul,red_self,zero_mul] at he
  exact sub_eq_zero.mp he

end Writes
end NcCubic.Paper.Polar.Formal.Stage
