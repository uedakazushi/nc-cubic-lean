/- The three families of coefficient products, before sheafification.
No condition is imposed on the plane restrictions or on their gradients. -/
module
public import NcCubic.Statement
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
variable {R : Type*} [CommRing R] {k m : ℕ}
abbrev Point (k m : ℕ) (R : Type*) := BlockIndex k m → R
abbrev Array (k : ℕ) (R : Type*) := Fin k → Fin 3 → R
abbrev Choice (k : ℕ) := Fin k → Fin 3

variable (A : Array k R) (S : Finset (Fin k)) (j : ℕ) (c : R)

def factors : Prop := ∀ I ⊆ S, I.card = j → ∀ u : Choice k, c * ∏ s ∈ I, A s (u s) = 0

@[simp] theorem factors_zero : factors A S 0 c ↔ c = 0 := by
  constructor
  · intro h
    simpa using h ∅ (Finset.empty_subset S) rfl (fun _ => 0)
  · rintro rfl
    simp [factors]

@[simp] theorem factors_trivial : factors A S j 0 := by simp [factors]

@[simp] theorem factors_empty : factors A ∅ (j+1) c := by
  intro I h hI
  simp [Finset.subset_empty.mp h] at hI

theorem factors_insert {s : Fin k} (hs : s ∉ S) :
    factors A (insert s S) (j+1) c ↔
      factors A S (j+1) c ∧ ∀ i, factors A S j (A s i * c) := by
  constructor
  · intro h
    refine ⟨fun I hI => h I (hI.trans (Finset.subset_insert _ _)), ?_⟩
    intro i I hI hi u
    have hsi : s ∉ I := fun e => hs (hI e)
    have hh := h (insert s I) (Finset.insert_subset_insert s hI)
      (by rw [Finset.card_insert_of_notMem hsi, hi]) (Function.update u s i)
    have e : ∏ t ∈ I, A t ((Function.update u s i) t) = ∏ t ∈ I, A t (u t) := by
      refine Finset.prod_congr rfl (fun t ht => ?_)
      rw [Function.update_of_ne (show t ≠ s from by rintro rfl; exact hsi ht)]
    rw [Finset.prod_insert hsi, Function.update_self, e, ← mul_assoc, mul_comm c] at hh
    exact hh
  · rintro ⟨h₀,h₁⟩ I hI hi u
    by_cases hsi : s ∈ I
    · have hle : I.erase s ⊆ S := by
        intro t ht
        obtain ⟨hne,ht'⟩ := Finset.mem_erase.mp ht
        exact (Finset.mem_insert.mp (hI ht')).resolve_left hne
      have hh := h₁ (u s) _ hle (by rw [Finset.card_erase_of_mem hsi, hi, Nat.add_sub_cancel]) u
      rw [← Finset.mul_prod_erase _ _ hsi, ← mul_assoc, mul_comm c]
      exact hh
    · refine h₀ I ?_ hi u
      intro t ht
      exact (Finset.mem_insert.mp (hI ht)).resolve_left (by rintro rfl; exact hsi ht)

variable (x : Point k m R) (s : Fin k)

/-- The Euler contraction pₛ in the block s. -/
def radial : R := ∑ i, x (.inl (s,i)) * A s i

def omitBlock : Point k m R :=
  Sum.elim (fun p => if p.1 = s then 0 else x (.inl p)) (fun i => x (.inr i))

@[simp] theorem omit_self (i : Fin 3) : omitBlock x s (.inl (s,i)) = 0 := by simp [omitBlock]

@[simp] theorem omit_other {t : Fin k} (h : t ≠ s) (i : Fin 3) :
    omitBlock x s (.inl (t,i)) = x (.inl (t,i)) := by simp [omitBlock,h]

@[simp] theorem omit_central (i : Fin m) : omitBlock x s (.inr i) = x (.inr i) := rfl

theorem radial_smul (r : R) : radial A (r • x) s = r * radial A x s := by
  simp [radial, Finset.mul_sum, mul_assoc]

theorem radial_omit {t : Fin k} (ht : t ≠ s) :
    radial A (omitBlock x s) t = radial A x t := by simp [radial, ht]

/-- The last two families respectively meet a block in one and three
basis vectors. Writing products over S.erase t keeps t out of the product. -/
def conditions : Prop :=
  (∀ i, factors A S j (x (.inr i))) ∧
  (∀ t i, factors A (S.erase t) j (x (.inl (t,i)))) ∧
  ∀ t ∈ S, ∀ l, j = l+1 → factors A (S.erase t) l (radial A x t)

@[simp] theorem conditions_zero : conditions A S 0 x ↔ x = 0 := by
  simp only [conditions, factors_zero, Nat.zero_ne_add_one, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨hu,hx⟩
    funext i
    rcases i with ⟨s,i⟩ | i
    · exact hx s i
    · exact hu i
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩

@[simp] theorem conditions_empty : conditions A ∅ (j+1) x := by simp [conditions]

theorem conditions_succ :
    conditions A S (j+1) x ↔
    (∀ i, factors A S (j+1) (x (.inr i))) ∧
    (∀ t i, factors A (S.erase t) (j+1) (x (.inl (t,i)))) ∧
    (∀ t ∈ S, factors A (S.erase t) j (radial A x t)) := by
  simp [conditions]


theorem factors_insert_general (hs : s ∉ S) :
    factors A (insert s S) j c ↔ factors A S j c ∧
      ∀ i l, j = l+1 → factors A S l (A s i * c) := by
  cases j with
  | zero => simp
  | succ l => simp [factors_insert A S l c hs]

/-- Selecting a new block distinguishes the four exterior degrees.
The cases are no index, one index, two indices and the whole triple. -/
theorem conditions_insert (hs : s ∉ S) :
    conditions A (insert s S) (j+1) x ↔
      conditions A S (j+1) (omitBlock x s) ∧
      (∀ i, factors A S (j+1) (x (.inl (s,i)))) ∧
      (∀ i, conditions A S j (A s i • omitBlock x s)) ∧
      factors A S j (radial A x s) := by
  have hne {t} (ht : t ∈ S) : t ≠ s := by rintro rfl; exact hs ht
  have hse (t) : s ∉ S.erase t := fun h => hs (Finset.mem_of_mem_erase h)
  have he : (insert s S).erase s = S := by simp [Finset.erase_insert_eq_erase, hs]
  rw [conditions_succ, conditions_succ]
  constructor
  · rintro ⟨hu,hb,hp⟩
    have u i := (factors_insert A S j _ hs).mp (hu i)
    have b t (ht : t ≠ s) i :=
      (factors_insert A (S.erase t) j _ (hse t)).mp
        (by rw [← Finset.erase_insert_of_ne ht.symm]; exact hb t i :
          factors A (insert s (S.erase t)) (j+1) (x (.inl (t,i))))
    have p t (ht : t ∈ S) := (factors_insert_general A (S.erase t) j _ s (hse t)).mp
      (by rw [← Finset.erase_insert_of_ne (hne ht).symm]
          exact hp t (Finset.mem_insert_of_mem ht) :
        factors A (insert s (S.erase t)) j (radial A x t))
    refine ⟨⟨fun i => (u i).1, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t i
      by_cases ht : t = s
      · simp [ht]
      · rw [omit_other _ _ ht]; exact (b t ht i).1
    · intro t ht
      rw [radial_omit A _ _ (hne ht)]
      exact (p t ht).1
    · intro i
      rw [← he]
      exact hb s i
    · intro i
      refine ⟨fun l => (u l).2 i,?_,?_⟩
      · intro t r
        by_cases ht : t = s
        · simp [ht]
        · rw [Pi.smul_apply, smul_eq_mul, omit_other _ _ ht]
          exact (b t ht r).2 i
      · intro t ht l h
        rw [radial_smul, radial_omit A _ _ (hne ht)]
        exact (p t ht).2 i l h
    · rw [← he]
      exact hp s (Finset.mem_insert_self _ _)
  · rintro ⟨⟨hu,hb,hp⟩,hy,hz,hw⟩
    refine ⟨fun i => (factors_insert A S j _ hs).mpr
      ⟨hu i, fun l => (hz l).1 i⟩,?_,?_⟩
    · intro t i
      by_cases ht : t = s
      · subst t; rw [he]; exact hy i
      rw [Finset.erase_insert_of_ne (Ne.symm ht), factors_insert A _ j _ (hse t)]
      exact ⟨by simpa only [omit_other _ _ ht] using hb t i,
        fun l => by simpa only [Pi.smul_apply, smul_eq_mul, omit_other _ _ ht]
          using (hz l).2.1 t i⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [he]; exact hw
      rw [Finset.erase_insert_of_ne (hne ht).symm, factors_insert_general A _ j _ _ (hse t)]
      exact ⟨by simpa only [radial_omit _ _ _ (hne ht)] using hp t ht,
        fun i l h => by simpa only [radial_smul, radial_omit _ _ _ (hne ht)]
          using (hz i).2.2 t ht l h⟩

end NcCubic.Degeneracy
