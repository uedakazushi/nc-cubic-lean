/- A-v66, eq:pg-fermat-egf. Labelling every part from 1 to k
identifies a restricted partition with a function whose fibres
all have cardinality at least three. -/
module
public import NcCubic.PaperFermatCounting
public import Mathlib.Data.Fintype.Perm

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Labelled
open Finset
set_option maxHeartbeats 480000

abbrev Maps (X : Type) (k : ℕ) :=
  {f : X → Fin k // ∀ a, 3 ≤ Nat.card {x : X // f x = a}}

def number (N k : ℕ) := Nat.card (Maps (Fin N) k)

abbrev Labellings (N k : ℕ) :=
  Σ ρ : {ρ : Partition N // count ρ = k}, Part ρ.val ≃ Fin k

variable {N k : ℕ}

theorem fibre_eq (f : Fin N → Fin k) (a : Fin k) :
    (fibre f a).card = Nat.card {i // f i = a} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem class_eq (ρ : Partition N) (e : Part ρ ≃ Fin k) (a : Fin k) :
    fibre (e ∘ owner ρ) a = (e.symm a).val := by
  ext i
  rw [mem_fibre,Function.comp_apply,← e.eq_symm_apply,owner_eq_iff]

def colours (x : Labellings N k) : Maps (Fin N) k :=
  ⟨x.2 ∘ owner x.1.val,fun a => by rw [← fibre_eq,class_eq]; exact part_large _ _⟩

theorem large (f : Maps (Fin N) k) : ∀ a, 3 ≤ (fibre f.val a).card :=
  fun a => (fibre_eq _ _).symm ▸ f.property a

def underlying (f : Maps (Fin N) k) : Partition N :=
  ofAssignment f.val (large f)

theorem recover (x : Labellings N k) : underlying (colours x) = x.1.val := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨a,e⟩ := (assignmentEquiv (colours x).val (large (colours x))).surjective ⟨B,hB⟩
    have h : fibre (x.2 ∘ owner x.1.val) a = B := congrArg Subtype.val e
    rw [← h,class_eq]
    exact (x.2.symm a).property
  intro hB
  let D : Part x.1.val := ⟨B,hB⟩
  have h := fibre_mem (x.2 ∘ owner x.1.val) (large (colours x)) (x.2 D)
  rw [class_eq,x.2.symm_apply_apply] at h
  exact h

theorem bijective (N k : ℕ) : Function.Bijective (colours (N := N) (k := k)) := by
  constructor
  · rintro ⟨ρ,e⟩ ⟨τ,g⟩ h
    have hρ : ρ = τ := Subtype.ext
      ((recover ⟨ρ,e⟩).symm.trans ((congrArg underlying h).trans (recover ⟨τ,g⟩)))
    subst τ
    suffices e = g by rw [this]
    apply Equiv.ext
    intro B
    obtain ⟨i,rfl⟩ := owner_surjective ρ.val B
    exact congrFun (congrArg Subtype.val h) i
  intro f
  let e := (assignmentEquiv f.val (large f)).symm
  refine ⟨⟨⟨underlying f,(Fintype.card_congr e).trans (Fintype.card_fin _)⟩,e⟩,?_⟩
  apply Subtype.ext
  funext i
  change e (owner (ofAssignment f.val (large f)) i) = f.val i
  rw [owner_assignment]
  exact e.apply_symm_apply _

theorem labelled_count (N k : ℕ) : number N k = restrictedStirling N k * k.factorial := by
  classical
  have h (ρ : {ρ : Partition N // count ρ = k}) :
      Nat.card (Part ρ.val ≃ Fin k) = k.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_equiv (Fintype.equivFinOfCardEq ρ.property)]
    exact congrArg Nat.factorial ρ.property
  let e : Labellings N k ≃ Maps (Fin N) k := Equiv.ofBijective colours (bijective N k)
  rw [number,← Nat.card_congr e,Nat.card_sigma]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,restrictedStirling,
    Nat.card_eq_fintype_card]

theorem congr {X Y : Type} (e : X ≃ Y) :
    Nat.card (Maps X k) = Nat.card (Maps Y k) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl _)) ?_
  intro f
  apply forall_congr'
  intro a
  have h : Nat.card {x // f x = a} = Nat.card {y // (Equiv.arrowCongr e
      (Equiv.refl (Fin k)) f) y = a} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv e (by intro x; simp)
  rw [h]

end NcCubic.Paper.Fermat.Labelled
