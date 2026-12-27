/- Isolate the first labelled part and relabel its complement.
This bijection supplies the convolution in eq:pg-fermat-egf. -/
module
public import NcCubic.PaperFermatLabelled
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Labelled
open Finset
set_option maxHeartbeats 430000
variable {N k : ℕ}

abbrev Blocks (N : ℕ) := {B : Finset (Fin N) // 3 ≤ B.card}
abbrev Outside (B : Finset (Fin N)) := {i : Fin N // i ∉ B}
abbrev Split (N k : ℕ) := Σ B : Blocks N, Maps (Outside B.val) k

section
variable (B : Finset (Fin N)) (f : Outside B → Fin k)

def join (i : Fin N) : Fin (k+1) :=
  if h : i ∈ B then 0 else (f ⟨i,h⟩).succ

theorem join_zero : fibre (join B f) 0 = B := by
  ext i
  rw [mem_fibre,join]
  split <;> simp_all

theorem join_succ (a : Fin k) :
    Nat.card {i : Fin N // join B f i = a.succ} = Nat.card {i // f i = a} := by
  let g : {i // f i = a} → {i : Fin N // join B f i = a.succ} := fun i =>
    ⟨i.val.val,by rw [join,dite_eq_right i.val.property,i.property]⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨fun i j h => by
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he),?_⟩
  rintro ⟨i,hi⟩
  rw [join] at hi
  split at hi
  · exact (Fin.succ_ne_zero _ hi.symm).elim
  next h => exact ⟨⟨⟨i,h⟩,Fin.succ_injective k hi⟩,rfl⟩

theorem outside_card : Fintype.card (Outside B) = N - B.card := by
  let e : Outside B ≃ ↑(Bᶜ) := Equiv.subtypeEquiv (Equiv.refl _) (fun i => mem_compl.symm)
  rw [Fintype.card_congr e,Fintype.card_coe,card_compl,Fintype.card_fin]

end

def merge (x : Split N k) : Maps (Fin N) (k+1) :=
  ⟨join x.1.val x.2.val,by
    intro a
    cases a using Fin.cases with
    | zero => rw [← fibre_eq,join_zero]; exact x.1.property
    | succ i => rw [join_succ]; exact x.2.property i⟩

theorem merge_injective : Function.Injective (merge (N := N) (k := k)) := by
  rintro ⟨B,f⟩ ⟨D,g⟩ h
  have e : join B.val f.val = join D.val g.val := congrArg Subtype.val h
  have he : B = D := by
    apply Subtype.ext
    rw [← join_zero B.val f.val,e,join_zero]
  subst D
  suffices f = g by rw [this]
  apply Subtype.ext
  funext i
  have hi := congrFun e i.val
  simp only [join,dite_eq_right i.property,Fin.succ_inj] at hi
  exact hi

theorem merge_surjective : Function.Surjective (merge (N := N) (k := k)) := by
  intro g
  let B := fibre g.val 0
  have hB : 3 ≤ B.card := large g 0
  have hn (i : Outside B) : g.val i.val ≠ 0 := fun e => i.property ((mem_fibre _ _ _).mpr e)
  let f : Outside B → Fin k := fun i => (g.val i.val).pred (hn i)
  have he : join B f = g.val := by
    funext i
    rw [join]
    split
    next h => exact ((mem_fibre _ _ _).mp h).symm
    next h => exact Fin.succ_pred _ _
  have hf (a : Fin k) : 3 ≤ Nat.card {i // f i = a} := by
    rw [← join_succ,he]
    exact g.property _
  exact ⟨⟨⟨B,hB⟩,⟨f,hf⟩⟩,Subtype.ext he⟩

theorem split_count (N k : ℕ) :
    number N (k+1) = ∑ B : Blocks N, number (N - B.val.card) k := by
  classical
  let e : Split N k ≃ Maps (Fin N) (k+1) := Equiv.ofBijective merge
    ⟨merge_injective,merge_surjective⟩
  rw [number,← Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_congr rfl fun B _ => congr (Fintype.equivFinOfCardEq (outside_card _))

theorem number_zero (N : ℕ) : number N 0 = if N = 0 then 1 else 0 := by
  cases N with
  | zero =>
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Fin.elim0,fun a => Fin.elim0 a⟩,?_⟩
    exact fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
  | succ N =>
    have : IsEmpty (Maps (Fin (N+1)) 0) := ⟨fun f => Fin.elim0 (f.val 0)⟩
    simp [number]

theorem number_succ (N k : ℕ) :
    number N (k+1) = ∑ i ∈ range (N+1), N.choose i *
      (if 3 ≤ i then number (N-i) k else 0) := by
  classical
  let f (i : ℕ) := if 3 ≤ i then number (N-i) k else 0
  have h := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin N))) f
  rw [powerset_univ,card_univ,Fintype.card_fin] at h
  simp only [smul_eq_mul] at h
  rw [split_count,← h]
  have he := Finset.sum_subtype (F := inferInstanceAs (Fintype (Blocks N))) (p := fun B : Finset (Fin N) => 3 ≤ B.card)
    (univ.filter (fun B => 3 ≤ B.card)) (by simp) (fun B => number (N-B.card) k)
  rw [← he,sum_filter]

end NcCubic.Paper.Fermat.Labelled
