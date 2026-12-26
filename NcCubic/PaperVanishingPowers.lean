/- The scalar identities for changing homogeneous coordinates and
clearing integer twists. -/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist

theorem zpow_split (t : ℤ) {x : ℂ} (hx : x ≠ 0) :
    x^t = x^t.toNat / x^(-t).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hx]
  congr 1
  omega

theorem transition (t : ℤ) {x y f g : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (y/x)^(-t).toNat * f = (y/x)^t.toNat * g) :
    x^t * f = y^t * g := by
  have hr : f = (y/x)^t * g := by
    rw [zpow_split _ (div_ne_zero hy hx)]
    field_simp
    exact (mul_comm ..).trans h
  rw [hr,div_zpow,← mul_assoc,mul_div_cancel₀ _ (zpow_ne_zero _ hx)]

theorem scale_weight {p : ℕ} {t : ℤ} (ht : t ≤ p) {x y f g : ℂ}
    (hx : x ≠ 0) (h : x^p * f = g) :
    x^((p : ℤ)-t).toNat * ((x*y)^t * f) = y^t * g := by
  rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr ht),zpow_sub₀ hx,mul_zpow,← h,
    zpow_natCast]
  field_simp

theorem clear_weight (t : ℤ) (m : ℕ) {x f g : ℂ} (hx : x ≠ 0) (h : x^m * f = g) :
    x^(m+(-t).toNat) * (x^t * f) = x^t.toNat * g := by
  rw [zpow_split t hx,pow_add,← h]
  field_simp

end NcCubic.Paper.LowTwist
