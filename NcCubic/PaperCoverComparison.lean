/- Compare complete intersections with monomial complete intersections. -/
module
public import NcCubic.PaperCoverRegular
public import NcCubic.PaperCoverHilbert

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K] [Finite σ]
omit [Finite σ] in
theorem homogeneous_of_list (rs : List (MvPolynomial σ K))
    (h : ∀ f ∈ rs, ∃ n, f.IsHomogeneous n) :
    (Ideal.ofList rs).IsHomogeneous (homogeneousSubmodule σ K) := by
  apply Ideal.homogeneous_span
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  exact ⟨n, hn⟩

theorem hilbert_of_step
    {rs : List (MvPolynomial σ K)} {a : MvPolynomial σ K} {d : ℕ}
    (h : IsWeaklyRegular (MvPolynomial σ K) (rs ++ [a]))
    (h0 : ∀ f ∈ rs, ∃ n, f.IsHomogeneous n)
    (ha : a.IsHomogeneous d) (n : ℕ) :
    hilbert (Ideal.ofList (rs ++ [a])) n +
      (if d ≤ n then hilbert (Ideal.ofList rs) (n-d) else 0) = hilbert (Ideal.ofList rs) n := by
  rw [Ideal.ofList_append, Ideal.ofList_singleton]
  exact hilbert_step (homogeneous_of_list _ h0) ha (regular_step h) n

/-- The Hilbert function is independent of the equations once their degrees
and regularity are fixed. Both orders follow the given list of pairs. -/
theorem hilbert_comparison (ts : List (MvPolynomial σ K × MvPolynomial σ K))
    (ht : ∀ t ∈ ts, ∃ d, t.1.IsHomogeneous d ∧ t.2.IsHomogeneous d)
    (h₁ : IsWeaklyRegular (MvPolynomial σ K) (ts.map Prod.fst))
    (h₂ : IsWeaklyRegular (MvPolynomial σ K) (ts.map Prod.snd)) (n : ℕ) :
    hilbert (Ideal.ofList (ts.map Prod.fst)) n = hilbert (Ideal.ofList (ts.map Prod.snd)) n := by
  induction ts using List.reverseRecOn generalizing n with
  | nil => rfl
  | append_singleton ts a ih =>
    simp only [List.map_append, List.map_singleton] at h₁ h₂ ⊢
    have ht' (t) (hts : t ∈ ts) := ht t (by simp [hts])
    obtain ⟨d,ha₁,ha₂⟩ := ht a (by simp)
    have h₁' := ((isWeaklyRegular_append_iff _ _ _).mp h₁).1
    have h₂' := ((isWeaklyRegular_append_iff _ _ _).mp h₂).1
    have hh₁ := hilbert_of_step h₁ (fun f hf => by
      obtain ⟨t,hts,rfl⟩ := List.mem_map.mp hf
      obtain ⟨e,h,_⟩ := ht' t hts
      exact ⟨e,h⟩) ha₁ n
    have hh₂ := hilbert_of_step h₂ (fun f hf => by
      obtain ⟨t,hts,rfl⟩ := List.mem_map.mp hf
      obtain ⟨e,_,h⟩ := ht' t hts
      exact ⟨e,h⟩) ha₂ n
    rw [ih ht' h₁' h₂' n, ih ht' h₁' h₂' (n-d)] at hh₁
    exact Nat.add_right_cancel (hh₁.trans hh₂.symm)

/-- In particular the two complete intersection quotients are isomorphic as
vector spaces, without any finite-dimensionality assumption on the quotients. -/
def comparison (ts : List (MvPolynomial σ K × MvPolynomial σ K))
    (ht : ∀ t ∈ ts, ∃ d, t.1.IsHomogeneous d ∧ t.2.IsHomogeneous d)
    (h₁ : IsWeaklyRegular (MvPolynomial σ K) (ts.map Prod.fst))
    (h₂ : IsWeaklyRegular (MvPolynomial σ K) (ts.map Prod.snd)) :
    (MvPolynomial σ K ⧸ Ideal.ofList (ts.map Prod.fst)) ≃ₗ[K]
      MvPolynomial σ K ⧸ Ideal.ofList (ts.map Prod.snd) := by
  apply equivOfHilbertEq _ _ (hilbert_comparison ts ht h₁ h₂)
  · apply homogeneous_of_list
    intro f hf
    obtain ⟨t,hts,rfl⟩ := List.mem_map.mp hf
    obtain ⟨d,h,_⟩ := ht t hts
    exact ⟨d,h⟩
  · apply homogeneous_of_list
    intro f hf
    obtain ⟨t,hts,rfl⟩ := List.mem_map.mp hf
    obtain ⟨d,_,h⟩ := ht t hts
    exact ⟨d,h⟩

end NcCubic.Paper.CriticalCover
