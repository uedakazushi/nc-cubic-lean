/- A frame chart. The active block s has the diagonal minor
diag(1 + zₛ, 1, 1); the other entries of its three columns are free.
The complementary columns are the standard vectors. -/
module
public import NcCubic.PaperRelativeParameters

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family Module FermatDimensions
variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m)
  {A B : Type} [CommRing A] [CommRing B]

theorem pivot_injective (s : Fin k) : Function.Injective (pivot e s) := by
  intro i j h
  simpa [pivot] using h

abbrev Outside (s : Fin k) := {i : Fin N // i ∉ Set.range (pivot e s)}
abbrev Slots := Σ s : Fin k, Option (Fin 3 × Outside e s)
abbrev ChartVar := Free (Slots e) k m
abbrev ChartRing := RingOf (Slots e) k m

theorem card_outside (s : Fin k) : Fintype.card (Outside e s) = N-3 := by
  unfold Outside
  rw [Fintype.card_subtype_compl (fun i => i ∈ Set.range (pivot e s)),
    Set.card_range_of_injective (pivot_injective e s),Fintype.card_fin,Fintype.card_fin]

theorem card_slots (hN : 3 ≤ N) : Fintype.card (Slots e) = k*(3*N-8) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_option,Fintype.card_prod,card_outside,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  congr 1
  omega

theorem card_chart (hN : 3 ≤ N) (h : N = 3*k + m) :
    (Fintype.card (ChartVar e) : ℤ) - (N:ℤ)^2 = relativeDim N k := by
  rw [Fintype.card_sum,card_slots e hN,Fintype.card_fin,relativeDim,
    show N - 3*k = m by omega]
  push_cast [Nat.cast_sub (show 8 ≤ 3*N by omega)]
  rw [allowed_finrank]

def entry (z : Slots e → A) (s : Fin k) (a : Fin 3) (i : Fin N) : A :=
  if h : i ∈ Set.range (pivot e s) then
    if pivot e s a = i then if a = 0 then 1 + z ⟨s,none⟩ else 1 else 0
  else z ⟨s,some (a,⟨i,h⟩)⟩

def normalize (z : Slots e → A) : Square N A := Matrix.of fun i j =>
  Sum.elim (fun p => entry e z p.1 p.2 i) (fun _ => if j = i then 1 else 0) (e j)

def chart : Square N (ChartRing e) := normalize e (fun i => X (.inl i))

theorem active_normalize (z : Slots e → A) (s : Fin k) (a : Fin 3) (i : Fin N) :
    active e (normalize e z) s a i = entry e z s a i := by
  simp [active,pivot,normalize]

theorem entry_pivot (z : Slots e → A) (s : Fin k) (a b : Fin 3) :
    entry e z s a (pivot e s b) =
      if a = b then if a = 0 then 1 + z ⟨s,none⟩ else 1 else 0 := by
  simp [entry,(pivot_injective e s).eq_iff]

theorem entry_outside (z : Slots e → A) (s : Fin k) (a : Fin 3) (i : Outside e s) :
    entry e z s a i = z ⟨s,some (a,i)⟩ := by
  simp [entry,i.property]

theorem normalize_base (f : A →+* B) (z : Slots e → A) :
    f.mapMatrix (normalize e z) = normalize e (f ∘ z) := by
  ext i j
  simp only [normalize,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply]
  cases e j with
  | inl p =>
    simp only [Sum.elim_inl,entry]
    split_ifs <;> simp
  | inr u =>
    simp only [Sum.elim_inr]
    split <;> simp

theorem normalize_zero : normalize e (0 : Slots e → A) = 1 := by
  ext i j
  rw [Matrix.one_apply,normalize,Matrix.of_apply]
  generalize hj : e j = w
  cases w with
  | inl p =>
    have he : pivot e p.1 p.2 = j := by rw [pivot,Prod.mk.eta,← hj,Equiv.symm_apply_apply]
    by_cases h : j = i
    · subst i
      rw [Sum.elim_inl,← he,entry_pivot]
      simp
    · simp [entry,he,h,Ne.symm h]
  | inr u => simp [eq_comm]

theorem value_chart (x : Input (Slots e) k m) :
    value (chart e) x = normalize e (x ∘ Sum.inl) := by
  rw [value,chart,normalize_base]
  simp [Function.comp_def]

theorem value_zero : value (chart e) 0 = 1 := by
  rw [value_chart]
  exact normalize_zero e

end NcCubic.Paper.Relative
