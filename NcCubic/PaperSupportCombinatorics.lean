/- The two possibilities for the vanishing of the exterior coefficients.
Working over a domain includes the residue rings of non-closed points. -/
module

public import NcCubic.ExteriorCriteria

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open Degeneracy
open scoped Classical

variable {k m : ℕ} {R : Type} [CommRing R] (A : Array k R) (x : Point k m R)

def Critical (s : Fin k) : Prop := ∀ i, A s i = 0

def CenterZero : Prop := ∀ j, x (.inr j) = 0

def OffBlock (s : Fin k) : Prop := ∀ i, x (.inl (s,i)) = 0

def OnJoin (L : Finset (Fin k)) : Prop :=
  CenterZero x ∧ (∀ t ∉ L, OffBlock x t) ∧ ∀ t ∈ L, radial A x t = 0

theorem Critical.radial_zero {A : Array k R} {s : Fin k} (hs : Critical A s) :
    radial A x s = 0 := by unfold Critical at hs; simp [radial, hs]

theorem OffBlock.radial_zero {x : Point k m R} {s : Fin k} (hs : OffBlock x s) :
    radial A x s = 0 := by unfold OffBlock at hs; simp [radial, hs]

theorem product_zero {L J : Finset (Fin k)} (hA : ∀ t ∉ L, Critical A t)
    (hJ : ¬ J ⊆ L) (u : Choice k) : ∏ s ∈ J, A s (u s) = 0 := by
  obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp hJ
  exact Finset.prod_eq_zero ht (hA _ ht' _)

theorem product_zero_erased {L J : Finset (Fin k)} {t : Fin k}
    (hA : ∀ s ∉ L, Critical A s) (ht : t ∈ L)
    (hJ : J ⊆ Finset.univ.erase t) (hcard : L.card ≤ J.card) (u : Choice k) :
    ∏ s ∈ J, A s (u s) = 0 := by
  apply product_zero A hA _ u
  intro h
  have he := Finset.eq_of_subset_of_card_le h hcard
  exact Finset.notMem_erase t _ (hJ (he.symm ▸ ht))

variable {r : ℕ}

theorem conditions_of_critical {I : Finset (Fin k)} (hI : I.card = k-r)
    (hA : ∀ t ∈ I, Critical A t) : conditions A Finset.univ (r+1) x := by
  let L := Iᶜ
  have hL : L.card ≤ r := by simp [L, Finset.card_compl,hI]; omega
  have hv (t) (ht : t ∉ L) : Critical A t := hA t (by simpa [L] using ht)
  have hprod (c : R) (J : Finset (Fin k)) (hJ : J.card = r+1) (u : Choice k) :
      c * ∏ s ∈ J, A s (u s) = 0 := by
    rw [product_zero A hv (fun h => by have := Finset.card_le_card h; omega) u, mul_zero]
  rw [conditions_succ]
  refine ⟨fun _ J _ hJ u => hprod _ J hJ u, fun _ _ J _ hJ u => hprod _ J hJ u, ?_⟩
  intro t _ J hJ hc u
  by_cases ht : t ∈ L
  · rw [product_zero_erased A hv ht hJ (by omega) u, mul_zero]
  · rw [(hv t ht).radial_zero, zero_mul]

theorem conditions_of_join {L : Finset (Fin k)} (hL : L.card = r+1) (h : OnJoin A x L)
    (hA : CenterZero x → ∀ t, OffBlock x t → Critical A t) :
    conditions A Finset.univ (r+1) x := by
  have hv : ∀ t ∉ L, Critical A t := fun t ht => hA h.1 _ (h.2.1 t ht)
  rw [conditions_succ]
  refine ⟨fun j => by rw [h.1 j]; exact factors_trivial _ _ _,?_,?_⟩
  · intro t i J hJ hc u
    by_cases ht : t ∈ L
    · rw [product_zero_erased A hv ht hJ (by omega) u, mul_zero]
    · rw [h.2.1 t ht i, zero_mul]
  · intro t _
    have hz : radial A x t = 0 := by
      by_cases ht : t ∈ L
      · exact h.2.2 _ ht
      · exact (h.2.1 _ ht).radial_zero A
    rw [hz]
    exact factors_trivial _ _ _

variable [IsDomain R]

theorem support_iff (hA : CenterZero x → ∀ t, OffBlock x t → Critical A t) :
    conditions A Finset.univ (r+1) x ↔
      (∃ I : Finset (Fin k), I.card = k-r ∧ ∀ t ∈ I, Critical A t) ∨
      ∃ L : Finset (Fin k), L.card = r+1 ∧ OnJoin A x L := by
  refine ⟨fun h => ?_,?_⟩
  · let S := Finset.univ.filter fun s => ¬ Critical A s
    by_cases hs : S.card ≤ r
    · left
      have hc : k-r ≤ Sᶜ.card := by simp [Finset.card_compl]; omega
      obtain ⟨I,hI,hc⟩ := Finset.exists_subset_card_eq hc
      refine ⟨I,hc,fun t ht => ?_⟩
      simpa [S] using hI ht
    · right
      obtain ⟨L,hL,hc⟩ := Finset.exists_subset_card_eq (show r+1 ≤ S.card by omega)
      have hex (s : Fin k) : ∃ i, s ∈ L → A s i ≠ 0 := by
        by_cases h : s ∈ L
        · have hv : ¬ Critical A s := (Finset.mem_filter.mp (hL h)).2
          unfold Critical at hv
          obtain ⟨i,hi⟩ := not_forall.mp hv
          exact ⟨i,fun _ => hi⟩
        · exact ⟨0,fun hs => (h hs).elim⟩
      choose u hu using hex
      have hnz : ∏ s ∈ L, A s (u s) ≠ 0 := Finset.prod_ne_zero_iff.mpr hu
      obtain ⟨h₁,h₂,h₃⟩ := (conditions_succ A Finset.univ r x).mp h
      refine ⟨L,hc,fun j => (mul_eq_zero.mp (h₁ j L (Finset.subset_univ _) hc u)).resolve_right hnz,
        fun t ht i => ?_,fun t ht => ?_⟩
      · have hl : L ⊆ Finset.univ.erase t := by
          intro s hst
          exact Finset.mem_erase.mpr ⟨fun he => ht (he ▸ hst),Finset.mem_univ _⟩
        exact (mul_eq_zero.mp (h₂ t i L hl hc u)).resolve_right hnz
      · have hl : L.erase t ⊆ Finset.univ.erase t := Finset.erase_subset_erase t (Finset.subset_univ _)
        have he := h₃ t (Finset.mem_univ _) (L.erase t) hl
          (by rw [Finset.card_erase_of_mem ht, hc, Nat.add_sub_cancel]) u
        exact (mul_eq_zero.mp he).resolve_right <| Finset.prod_ne_zero_iff.mpr fun s hs =>
          hu s (Finset.mem_of_mem_erase hs)
  · rintro (⟨I,hI,h⟩ | ⟨L,hL,h⟩)
    · exact conditions_of_critical A x hI h
    · exact conditions_of_join A x hL h hA

end NcCubic.Paper.DegeneracySupport
