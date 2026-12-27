/- Fixed-scheme columns in the numerical table following
eq:pg-fermat-egf. Zero records an absent rank. -/
module
public import NcCubic.PaperFermatSplit

@[expose] public section
namespace NcCubic.Paper.Fermat
open Finset
set_option maxHeartbeats 540000
namespace Table

theorem too_many {N k : ℕ} (h : N < 3*k) : restrictedStirling N k = 0 := by
  have : IsEmpty {ρ : Partition N // count ρ = k} := by
    refine ⟨fun ρ => h.not_ge ?_⟩
    rw [← ρ.property]
    exact parts_le _
  exact Nat.card_eq_zero.mpr (.inl this)

def addTerms (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addTerms f n + f n

theorem addTerms_eq (f : ℕ → ℕ) (n : ℕ) : addTerms f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addTerms]
  | succ n ih => rw [addTerms,ih,sum_range_succ]

def labels : ℕ → ℕ → ℕ
  | 0, N => if N = 0 then 1 else 0
  | k+1, N => if 3*(k+1) ≤ N then
      addTerms (fun i => if 3 ≤ i then Nat.fast_choose N i * labels k (N-i) else 0) (N+1)
    else 0

theorem labels_eq (k N : ℕ) : labels k N = Labelled.number N k := by
  induction k generalizing N with
  | zero => exact (Labelled.number_zero N).symm
  | succ k ih =>
    rw [labels]
    split
    · rw [addTerms_eq,Labelled.number_succ]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih,Nat.choose_eq_fast_choose]
      split <;> simp
    next h => rw [Labelled.labelled_count,too_many (Nat.lt_of_not_ge h),zero_mul]

def countAt (N k : ℕ) := labels k N / k.factorial

theorem countAt_eq (N k : ℕ) : countAt N k = restrictedStirling N k := by
  rw [countAt,labels_eq,Labelled.labelled_count,Nat.mul_div_cancel _ (Nat.factorial_pos _)]

theorem total {N : ℕ} (h : 5 ≤ N) (hu : N ≤ 12) :
    Nat.card (irreducibleComponents (PrimeSpectrum (Fixed N))) =
      restrictedStirling N 1 + restrictedStirling N 2 +
      restrictedStirling N 3 + restrictedStirling N 4 := by
  rw [components_count h]
  have e : ∑ k ∈ Icc 1 (N/3), restrictedStirling N k =
      ∑ k ∈ Icc 1 4, restrictedStirling N k := by
    refine Finset.sum_subset (fun k hk => ?_) ?_
    · simp only [mem_Icc] at hk ⊢
      omega
    intro k hk h'
    simp only [mem_Icc] at hk h'
    exact too_many (by omega)
  rw [e,show Icc 1 4 = {1,2,3,4} by decide]
  simp [add_assoc]

/-- Columns for generic ranks 2, 4, 6, 8, followed by the total. -/
noncomputable def schemeRow (N : ℕ) : List ℕ :=
  [restrictedStirling N 1,restrictedStirling N 2,restrictedStirling N 3,
   restrictedStirling N 4,Nat.card (irreducibleComponents (PrimeSpectrum (Fixed N)))]

def row (N : ℕ) : List ℕ :=
  [countAt N 1,countAt N 2,countAt N 3,countAt N 4,
   countAt N 1 + countAt N 2 + countAt N 3 + countAt N 4]

theorem rows :
    [5,6,7,8,9,10,11,12].map schemeRow =
      [[1,0,0,0,1],[1,10,0,0,11],[1,35,0,0,36],[1,91,0,0,92],
       [1,210,280,0,491],[1,456,2100,0,2557],[1,957,10395,0,11353],
       [1,1969,42735,15400,60105]] := by
  trans [5,6,7,8,9,10,11,12].map row
  · apply List.map_congr_left
    intro N hN
    simp at hN
    rw [schemeRow,row,total (by omega) (by omega)]
    simp only [countAt_eq]
  decide

end Table
end NcCubic.Paper.Fermat
