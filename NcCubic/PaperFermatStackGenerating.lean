/- The generating function for the number of possible shapes, in the
coefficientwise topology on formal power series. -/
module
public import NcCubic.PaperFermatStackShape
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

def series : ℂ⟦X⟧ := ∏' i : ℕ, (1 - X ^ (i+3))⁻¹

theorem series_eq :
    series = PowerSeries.mk (fun n => ((Nat.Partition.restricted n (3 ≤ ·)).card : ℂ)) := by
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod]
  let f (i : ℕ) : ℂ⟦X⟧ :=
    if 3 ≤ i + 1 then ∑' j : ℕ, X ^ ((i + 1)*j) else 1
  have hi : Function.Injective (fun i : ℕ => i+2) := fun _ _ h => Nat.add_right_cancel h
  have hs : Function.mulSupport f ⊆ Set.range (fun i : ℕ => i+2) := by
    intro i h
    have he : 3 ≤ i + 1 := by
      by_contra hn
      exact h (ite_eq_right hn)
    exact ⟨i-2,by dsimp; omega⟩
  rw [← hi.tprod_eq hs,series]
  apply tprod_congr
  intro i
  dsimp only [f]
  rw [ite_eq_left (by omega)]
  simp only [pow_mul]
  apply PowerSeries.inv_eq_iff_mul_eq_one (by simp) |>.mpr
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

theorem series_coeff (N : ℕ) : series.coeff N = (Nat.card (Shapes N) : ℂ) := by
  rw [series_eq,coeff_mk]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

end NcCubic.Paper.Fermat
