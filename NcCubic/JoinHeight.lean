/- The affine dimension of a cone cut out in independent sets of variables. -/
module
public import NcCubic.JoinProduct
public import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

theorem eq_nat_of_add_eq {d : WithBot ℕ∞} {n m : ℕ}
    (h : d + (m : WithBot ℕ∞) = ↑(n + m)) : d = n := by
  have hn : d ≠ ⊥ := by
    rintro rfl
    rw [WithBot.bot_add, eq_comm] at h
    simp at h
  lift d to ℕ∞ using hn with e
  have he : e + m = ((n + m : ℕ) : ℕ∞) := by exact_mod_cast h
  have ht : e ≠ ⊤ := by
    rintro rfl
    rw [top_add, eq_comm] at he
    simp at he
  lift e to ℕ using ht with l
  have hl : l + m = n + m := by exact_mod_cast he
  simp [Nat.add_right_cancel hl]

variable {σ : Type} [Finite σ]
abbrev GrIdeal (σ : Type) := HomogeneousIdeal (homogeneousSubmodule σ ℂ)

/-- Height strictly below the vertex height gives a nonempty standard chart. -/
theorem relevant (I : Ideal (MvPolynomial σ ℂ)) [I.IsPrime]
    (hl : I.height < Nat.card σ) : ∃ a, X a ∉ I := by
  by_contra! h
  have hx : (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ))).radical.IsMaximal :=
    GradientSyzygy.radical_span_isMaximal X (Nat.one_ne_zero)
      (isHomogeneous_X ℂ) (fun x h => by funext i; simpa using h i)
  have hs : Ideal.span (Set.range X) ≤ I := by
    rw [Ideal.span_le, Set.range_subset_iff]
    exact h
  have hp := (inferInstance : I.IsPrime)
  have hm : I.IsMaximal := hx.eq_of_le hp.ne_top ((Ideal.radical_mono hs).trans hp.radical.le) ▸ hx
  rw [Stacks.MvPolynomial.height_eq_natCard_of_isMaximal ℂ σ I] at hl
  exact lt_irrefl _ hl

namespace Independent
variable {ι : Type} {p : ι → MvPolynomial σ ℂ} {B : ι → Set σ} (h : Independent p B)
  (I : Finset ι)

def ideal (h : Independent p B) (I : Finset ι) : GrIdeal σ where
  toSubmodule := cone (p := p) I
  is_homogeneous' := by
    change (cone (p := p) I).IsHomogeneous _
    rw [cone_eq]
    apply Ideal.IsHomogeneous.radical
    apply Ideal.homogeneous_span
    rintro _ ⟨i,_,rfl⟩
    obtain ⟨d,_,hd⟩ := h.homogeneous i
    exact ⟨d,(mem_homogeneousSubmodule d _).mpr hd⟩

instance isPrime : (h.ideal I).toIdeal.IsPrime := h.prime_cone I

theorem vertex (a : σ) : X a - 1 ∉ (h.ideal I).toIdeal := by
  intro hx
  have he := mem_vanishingIdeal_iff.mp (show X a - 1 ∈ cone (p := p) I from hx) _ (h.origin I)
  simp at he

theorem dimension {n : ℕ} (hn : Nat.card σ = n + I.card) :
    ringKrullDim (MvPolynomial σ ℂ ⧸ (h.ideal I).toIdeal) = n := by
  apply eq_nat_of_add_eq (m := I.card)
  have he := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim
    ℂ (MvPolynomial σ ℂ) (h.ideal I).toIdeal (h.height I)
  rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial, hn] at he
  simpa using he

end Independent
end NcCubic.Join
