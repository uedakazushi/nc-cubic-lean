/- The relative component dimension, with the binomial coefficients
as in equation pg-relative-dim. This is an identity of integers. -/
module
public import NcCubic.FermatDimensions
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace NcCubic.FermatDimensions

theorem quadrics_choose (m : ℕ) : quadrics m = (m+1).choose 2 := by
  rw [quadrics,Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm]

theorem cubics_choose (m : ℕ) : cubics m = (m+2).choose 3 := by
  have he : (m+2) * quadrics m = (m+2).choose 3 * 3 := by
    rw [quadrics_choose]
    exact Nat.add_one_mul_choose_eq (m+1) 2
  have hc : 6 * cubics m = 6 * (m+2).choose 3 := by
    calc
      _ = m * (m+1) * (m+2) := six_cubics _
      _ = 2 * ((m+2) * quadrics m) := by rw [← twice_quadrics]; ring
      _ = _ := by rw [he]; ring
  omega

theorem relativeDim_choose (N k : ℕ) :
    let m := N - 3*k
    relativeDim N k =
      (k : ℤ) * (3 * (N : ℤ) - 8) + (m + 2).choose 3 +
      (k : ℤ) * (10 + 6 * (m : ℤ) + 3 * ((m+1).choose 2 : ℤ)) - (N : ℤ)^2 := by
  dsimp only [relativeDim,allowed]
  rw [cubics_choose,quadrics_choose,← Int.add_assoc]

end NcCubic.FermatDimensions
