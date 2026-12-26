/- The ideals of the products of cones form an antichain. One mixed
coordinate detects a split, and the cubic Cramer relation detects a
merger, without dimension comparisons. -/
module

public import NcCubic.PaperFermatPlucker
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat

variable {N : ℕ} {ρ σ : Partition N}

theorem refine_of_le (h : coneIdeal σ ≤ coneIdeal ρ)
    {i j : Fin N} (he : owner ρ i = owner ρ j) : owner σ i = owner σ j := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨l,hl,hli,hlj⟩ := third ρ (B := owner ρ j) (i := i) (j := j)
  let t : Triple N := ![i,j,l]
  have hin : Inside ρ (owner ρ j) t := by
    intro a
    fin_cases a <;> simp [t,he,hl]
  have hinj : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [t] at hab ⊢ <;> grind
  by_contra hn
  apply u_not_mem ρ hin hinj
  apply h
  apply u_mem
  rintro ⟨B,hB⟩
  exact hn ((hB 0).trans (hB 1).symm)

theorem owner_equiv_of_le (h : coneIdeal σ ≤ coneIdeal ρ) (i j : Fin N) :
    owner ρ i = owner ρ j ↔ owner σ i = owner σ j := by
  refine ⟨refine_of_le h,?_⟩
  intro he
  by_contra hn
  have hi : Inside σ (owner σ j) (pivot ρ (owner ρ i)) := fun a =>
    (refine_of_le h (pivot_owner ρ (owner ρ i) a)).trans he
  have hj : Inside σ (owner σ j) (pivot ρ (owner ρ j)) := fun a =>
    refine_of_le h (pivot_owner ρ (owner ρ j) a)
  exact relation_not_mem ρ (inside_pivot ρ _) (inside_pivot ρ _) hn
    (pivot ρ _).injective (pivot ρ _).injective (h (relation_mem σ hi hj))

theorem partition_ext (h : ∀ i j, owner ρ i = owner ρ j ↔ owner σ i = owner σ j) :
    ρ = σ := by
  have ho (i : Fin N) : (owner ρ i).val = (owner σ i).val := by
    ext j
    rw [← owner_eq_iff ρ, ← owner_eq_iff σ, h]
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨i,hi⟩ := owner_surjective ρ ⟨B,hB⟩
    have h' : (owner ρ i).val = B := congrArg Subtype.val hi
    rw [← h', ho]
    exact (owner σ i).property
  · intro hB
    obtain ⟨i,hi⟩ := owner_surjective σ ⟨B,hB⟩
    have h' : (owner σ i).val = B := congrArg Subtype.val hi
    rw [← h', ← ho]
    exact (owner ρ i).property

theorem coneIdeal_le_iff : coneIdeal σ ≤ coneIdeal ρ ↔ σ = ρ :=
  ⟨fun h => (partition_ext (owner_equiv_of_le h)).symm, fun h => by rw [h]⟩

theorem coneIdeal_injective (N : ℕ) : Function.Injective (coneIdeal (N := N)) :=
  fun _ _ h => coneIdeal_le_iff.mp h.le

end NcCubic.Paper.Fermat
