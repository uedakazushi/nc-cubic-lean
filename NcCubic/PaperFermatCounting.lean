/- Counting components, including those of the punctured scheme. -/
module
public import NcCubic.PaperFermatOpen

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat

/-- Restricted Stirling number of the second kind, with part size at least three. -/
def restrictedStirling (N k : ℕ) := Nat.card {ρ : Partition N // count ρ = k}

variable {N : ℕ} (hN : 5 ≤ N)

theorem partitions_eq_sum (hn : 0 < N) :
    Nat.card (Partition N) = ∑ k ∈ Finset.Icc 1 (N/3), restrictedStirling N k := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (Finset.card_eq_sum_card_fiberwise (f := count)
    (t := Finset.Icc 1 (N/3)) ?_).trans ?_
  · intro ρ _
    exact Finset.mem_Icc.mpr ⟨parts_pos ρ hn,by have := parts_le ρ; unfold count; omega⟩
  · exact Finset.sum_congr rfl fun k _ => by
      rw [restrictedStirling,Nat.card_eq_fintype_card,Fintype.card_subtype]

include hN in
theorem components_count :
    Nat.card (irreducibleComponents (PrimeSpectrum (Fixed N))) =
      ∑ k ∈ Finset.Icc 1 (N/3), restrictedStirling N k :=
  (Nat.card_congr (componentEquiv hN).symm).trans (partitions_eq_sum (by omega))

theorem punctured_count :
    Nat.card (irreducibleComponents (punctured hN)) =
      ∑ k ∈ Finset.Icc 1 (N/3), restrictedStirling N k :=
  (Nat.card_congr (puncturedEquiv hN).symm).trans (partitions_eq_sum (by omega))

end NcCubic.Paper.Fermat
