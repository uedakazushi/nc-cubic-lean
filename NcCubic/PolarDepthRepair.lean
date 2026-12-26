/- The obstruction class of one section, and the correction obtained
when that class vanishes. -/
module
public import NcCubic.PolarDepthSections
public import NcCubic.PolarDepthObstruction
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} (L : Stage D k)
set_option maxHeartbeats 650000

def Recorded (b : Bool) (d : ι → ι → S N) (z : Ob (D.axis b)) : Prop :=
  Tracks (D.axis b) (fun i => red F.form (L.s i ^ 2)) (L.coord b)
    (fun i j => red F.form (d i j)) z.val

variable {L} {b : Bool} {a : ι} {p : S N} {w : ι → S N} {d : ι → ι → S N}

theorem Writes.record (H : L.Writes b a l p w d) (hl : l < k) :
    ∃ z, L.Recorded b d z := by
  refine obstruct (L.cover.power 2) ((show (3 : ℕ∞) ≤ 4 by decide).trans D.depth_base)
    (L.coord_line b) ?_
  intro i j m c
  rw [← mul_assoc,← L.transport b i j c]
  linear_combination L.coord b i c * H.cocycle hl i j m

theorem Recorded.zero (h : L.Recorded b d 0) :
    ∃ v : ι → R F.form, ∀ i j,
      red F.form (L.s i^2) * red F.form (L.s j^4) * red F.form (d i j) -
        red F.form (L.s i^2) * red F.form (L.s j^2) * red F.form (L.T b i j) * v j +
          red F.form (L.s j^6) * v i = 0 := by
  unfold Recorded at h
  rw [Submodule.coe_zero] at h
  have : IsDomain (R F.form) := D.integral
  obtain ⟨u,hu,hp⟩ := h.solve
  let v i := red F.form (L.r b i) * u i i
  have hv (i j : ι) : red F.form (L.s j ^ 2) * u j i = L.coord b j i * v j := by
    rw [← L.rel_diag b j]
    have hw := Parallel.trans (D.axis_ne b) (L.coord_line b j).symm (hp j)
    unfold v
    linear_combination red F.form (L.r b j) * hw j i
  refine ⟨v,?_⟩
  intro i j
  have he : red F.form (L.s i^2) * red F.form (d i j) =
      red F.form (L.s i^2) * red F.form (L.r b i) * u j i -
        red F.form (L.s j^2) * v i := by
    nth_rw 1 [← L.rel_diag b i]
    rw [mul_assoc,hu]
    unfold v
    ring
  rw [L.rel_frame]
  have hv' := hv i j
  simp only [map_pow] at he hv' ⊢
  linear_combination
    red F.form (L.s j)^4 * he + red F.form (L.s i)^2 *
      red F.form (L.r b i) * red F.form (L.s j)^2 * hv'

end NcCubic.Paper.Polar.Formal.Stage
