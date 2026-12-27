/- Recover a finite, nonnegative dimension as an integer. No truncation
of the subtraction is used to obtain the dimension formula. -/
module
public import NcCubic.StackQuotientLocalDimension

@[expose] public section
namespace NcCubic.Paper.StackQuotient.Dim

theorem finite_sub {δ : WithBot ℕ∞} {n m : ℕ} (he : δ + n = (m : WithBot ℕ∞)) :
    ∃ d : ℕ, δ = (d : WithBot ℕ∞) ∧ (d : ℤ) = (m : ℤ) - (n : ℤ) := by
  induction δ using WithBot.recBotCoe with
  | bot => simp at he
  | coe a =>
    change (a : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞) = ((m : ℕ∞) : WithBot ℕ∞) at he
    rw [← WithBot.coe_add, WithBot.coe_eq_coe] at he
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at he; exact (ENat.natCast_ne_top _ he.symm).elim
    | coe d =>
      have h : d + n = m := by exact_mod_cast he
      exact ⟨d,rfl,by omega⟩

end NcCubic.Paper.StackQuotient.Dim
