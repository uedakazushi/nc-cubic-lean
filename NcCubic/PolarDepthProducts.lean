/- Each paired polynomial reduces to the given matrix entry times
both multipliers. Every two-by-two minor vanishes on the thickening. -/
module
public import NcCubic.PolarDepthPair
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage.Paired
open MvPolynomial Family
variable {N k h : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} {L : Stage D k}
variable {a b : ι} {p q z t x y : S N} {v w r u : ι → S N}
set_option maxHeartbeats 650000

theorem initial (H : L.Paired v w z) (V : L.Representative true a h p v)
    (W : L.Representative false b h q w) (hk : 0 < k) :
    red F.form z = red F.form p * red F.form q * red F.form (D.A a b) := by
  have hd : 1 ≤ Module.depth (R F.form) (point F.form) (R F.form) :=
    (show (1 : ℕ∞) ≤ 4 by decide).trans D.depth_base
  apply sub_eq_zero.mp
  apply Koszul.cancel (L.cover.power 2) hd
  intro i
  have he := reduce hk (H i)
  rw [smul_eq_mul,mul_sub,← map_mul,← he,map_mul,V.initial,W.initial]
  have hu : L.U (!true) i a = L.u i * D.A a i := rfl
  have hw : L.U (!false) i b = L.s i * D.A i b := rfl
  rw [hu,hw]
  simp only [L.rel]
  simp only [map_mul,map_pow]
  linear_combination red F.form p * red F.form q * red F.form (L.u i)^2 *
    red F.form (D.t i) * D.rank_three a i b

theorem minor (H : L.Paired v w z) (H' : L.Paired r u t)
    (Hx : L.Paired v u x) (Hy : L.Paired r w y) (hk : 0 < k) :
    red (F.form^k) (z*t-x*y) = 0 := by
  have hd : 1 ≤ Module.depth (R (F.form^k)) (point (F.form^k)) (R (F.form^k)) :=
    (show (1 : ℕ∞) ≤ 4 by decide).trans (D.depth_power hk)
  apply Koszul.cancel (L.cover.layers k 4) hd
  intro i
  rw [smul_eq_mul,← map_mul,
    show L.s i^4 * (z*t-x*y) =
      (L.s i^2*z)*(L.s i^2*t) - (L.s i^2*x)*(L.s i^2*y) by ring,
    map_sub,map_mul,map_mul _ (L.s i^2*x),← H i,← H' i,← Hx i,← Hy i]
  simp only [map_mul]
  ring

end NcCubic.Paper.Polar.Formal.Stage.Paired
