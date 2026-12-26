/- Integer partitions as the orbit invariants of set partitions. Each
occurrence of a repeated part is kept as a separate label. -/
module
public import NcCubic.PaperFermatPartition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open Finset

abbrev Shapes (N : ℕ) := ↥(Nat.Partition.restricted N (3 ≤ ·))
variable {N : ℕ} (ρ : Partition N)

def sizes : Multiset ℕ :=
  (univ : Finset (Part ρ)).val.map fun B => B.val.card

theorem sizes_large (i : ℕ) (hi : i ∈ sizes ρ) : 3 ≤ i := by
  obtain ⟨B,_,rfl⟩ := Multiset.mem_map.mp hi
  exact part_large ρ B

theorem sizes_sum : (sizes ρ).sum = N := by
  rw [sizes,← sum_eq_multiset_sum]
  exact sum_parts ρ

def shape : Shapes N :=
  ⟨⟨sizes ρ,fun {i} hi => lt_of_lt_of_le (by decide : 0 < 3) (sizes_large ρ i hi),
    sizes_sum ρ⟩,mem_filter.mpr ⟨mem_univ _,sizes_large ρ⟩⟩

theorem sizes_card (i : ℕ) :
    Fintype.card {B : Part ρ // B.val.card = i} = (sizes ρ).count i := by
  rw [Fintype.card_subtype,sizes,Multiset.count_map]
  simp only [Finset.card,Finset.filter_val,eq_comm]
  rfl

variable (τ : Partition N)

theorem shape_equiv :
    shape ρ = shape τ ↔ ∃ e : Part ρ ≃ Part τ, ∀ B, B.val.card = (e B).val.card := by
  constructor
  · intro h
    have he : sizes ρ = sizes τ := congrArg (fun p : Shapes N => p.val.parts) h
    let b (i : ℕ) : {B : Part ρ // B.val.card = i} ≃ {B : Part τ // B.val.card = i} :=
      Fintype.equivOfCardEq (by rw [sizes_card,sizes_card,he])
    exact ⟨Equiv.ofFiberEquiv b,fun B => (Equiv.ofFiberEquiv_map b B).symm⟩
  · rintro ⟨e,he⟩
    apply Subtype.ext
    apply Nat.Partition.ext
    change sizes ρ = sizes τ
    rw [sizes,sizes,← Multiset.map_univ_val_equiv e,Multiset.map_map]
    exact congrArg (fun f : Part ρ → ℕ => univ.val.map f) (funext he)

theorem perm_of_shape (h : shape ρ = shape τ) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j,
      owner ρ i = owner ρ j ↔ owner τ (σ i) = owner τ (σ j) := by
  obtain ⟨e,he⟩ := (shape_equiv ρ τ).mp h
  let f : Fin N → Part τ := e ∘ owner ρ
  have hc (B : Part τ) : Fintype.card {i // f i = B} = Fintype.card {i // owner τ i = B} := by
    have hρ : {i // f i = B} ≃ (e.symm B).val := Equiv.subtypeEquiv (Equiv.refl _)
      (fun i => e.eq_symm_apply.symm.trans (owner_eq_iff ρ))
    have hτ : {i // owner τ i = B} ≃ B.val := Equiv.subtypeEquiv (Equiv.refl _)
      (fun i => owner_eq_iff τ)
    rw [Fintype.card_congr hρ,Fintype.card_congr hτ,Fintype.card_coe,Fintype.card_coe,
      he (e.symm B),e.apply_symm_apply]
  let b (B : Part τ) : {i // f i = B} ≃ {i // owner τ i = B} := Fintype.equivOfCardEq (hc B)
  refine ⟨Equiv.ofFiberEquiv b,fun i j => ?_⟩
  rw [Equiv.ofFiberEquiv_map b i,Equiv.ofFiberEquiv_map b j]
  exact e.injective.eq_iff.symm

theorem shape_of_perm (σ : Equiv.Perm (Fin N)) (h : ∀ i j,
    owner ρ i = owner ρ j ↔ owner τ (σ i) = owner τ (σ j)) : shape ρ = shape τ := by
  choose f hf using owner_surjective ρ
  let b (B : Part ρ) := owner τ (σ (f B))
  have hb (i : Fin N) : b (owner ρ i) = owner τ (σ i) := (h _ _).mp (hf _)
  have hi : Function.Injective b := by
    intro B C he
    simpa only [hf] using (h (f B) (f C)).mpr he
  have hs : Function.Surjective b := by
    intro C
    obtain ⟨i,rfl⟩ := owner_surjective τ C
    exact ⟨owner ρ (σ.symm i),(hb _).trans (congrArg _ (σ.apply_symm_apply i))⟩
  let e := Equiv.ofBijective b ⟨hi,hs⟩
  apply (shape_equiv ρ τ).mpr
  refine ⟨e,fun B => ?_⟩
  let d : B.val ≃ (e B).val := Equiv.subtypeEquiv σ (fun i => by
    change i ∈ B.val ↔ σ i ∈ (b B).val
    rw [← owner_eq_iff ρ,← owner_eq_iff τ,← hb,hi.eq_iff])
  exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr d).trans (Fintype.card_coe _))


theorem shape_surjective (N : ℕ) : Function.Surjective (shape (N := N)) := by
  classical
  intro p
  let I := p.val.parts.ToType
  let d (i : I) : ℕ := i.1
  have he : (univ : Finset I).val.map d = p.val.parts := Multiset.map_univ_coe _
  have hd : ∀ i ∈ p.val.parts, 3 ≤ i := (mem_filter.mp p.property).2
  have hc : Fintype.card (Σ i : I, Fin (d i)) = Fintype.card (Fin N) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,sum_eq_multiset_sum,he,p.val.parts_sum]
  let e : (Σ i : I, Fin (d i)) ≃ Fin N := Fintype.equivOfCardEq hc
  let f : Fin N → I := fun x => (e.symm x).1
  have hcard (i : I) : (fibre f i).card = d i := by
    let g : Fin (d i) → ↥(fibre f i) := fun j =>
      ⟨e ⟨i,j⟩,(mem_fibre _ _ _).mpr (by simp [f])⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j k h
        have hk : e ⟨i,j⟩ = e ⟨i,k⟩ := congrArg Subtype.val h
        exact eq_of_heq (Sigma.mk.inj (e.injective hk)).2
      · rintro ⟨x,hx⟩
        have hx' : (e.symm x).1 = i := (mem_fibre _ _ _).mp hx
        obtain ⟨⟨k,j⟩,rfl⟩ := e.surjective x
        rw [e.symm_apply_apply] at hx'
        change k = i at hx'
        subst k
        exact ⟨j,rfl⟩
    rw [← Fintype.card_coe,← Fintype.card_congr (Equiv.ofBijective g hg),Fintype.card_fin]
  have h (i : I) : 3 ≤ (fibre f i).card := by
    rw [hcard]
    exact hd _ (Multiset.coe_mem (x := i))
  refine ⟨ofAssignment f h,Subtype.ext (Nat.Partition.ext ?_)⟩
  change sizes (ofAssignment f h) = p.val.parts
  rw [sizes,← Multiset.map_univ_val_equiv (assignmentEquiv f h),Multiset.map_map]
  exact (congrArg (fun m : I → ℕ => univ.val.map m) (funext hcard)).trans he

end NcCubic.Paper.Fermat
