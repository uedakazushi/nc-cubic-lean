/- For two unequal parts one can identify the smaller part intrinsically.
Thus each such shape contributes one binomial coefficient. -/
module
public import NcCubic.PaperFermatPairs
public import NcCubic.PaperFermatStackShape

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open Finset
set_option maxHeartbeats 470000
variable {N a : ℕ}

theorem size_count (ρ : Partition N) : (sizes ρ).card = count ρ := by
  rw [sizes,Multiset.card_map,← Finset.card,Finset.card_univ]

theorem sizes_pair (ρ : Partition N) (B : Finset (Fin N))
    (h : ρ.val.parts = {B,Bᶜ}) : sizes ρ = {B.card,N - B.card} := by
  let D : Part ρ := ⟨B,by rw [h]; exact mem_insert_self _ _⟩
  let E : Part ρ := ⟨Bᶜ,by rw [h]; exact mem_insert_of_mem (mem_singleton_self _)⟩
  have hne : D ≠ E := by
    intro he
    obtain ⟨i,hi⟩ := ρ.val.nonempty_of_mem_parts D.property
    have e : B = Bᶜ := congrArg Subtype.val he
    have : i ∈ B := hi
    exact (mem_compl.mp (e ▸ this)) this
  have hu : (univ : Finset (Part ρ)) = {D,E} := by
    ext A
    have ha := (congrArg (fun x => A.val ∈ x) h).mp A.property
    rw [mem_insert,mem_singleton] at ha
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    exact ha.imp Subtype.ext Subtype.ext
  rw [sizes,hu,insert_val_of_notMem (by simpa using hne : D ∉ ({E} : Finset _)),
    singleton_val,Multiset.map_cons,Multiset.map_singleton]
  change ({B.card,Bᶜ.card} : Multiset ℕ) = _
  rw [card_compl,Fintype.card_fin]

theorem sizes_of_part (ρ : Partition N) (hρ : count ρ = 2) (B : Part ρ) :
    sizes ρ = {B.val.card,N - B.val.card} := by
  obtain ⟨i,hi⟩ := ρ.val.nonempty_of_mem_parts B.property
  apply sizes_pair
  apply (double_parts ρ hρ i).trans
  rw [ρ.val.part_eq_of_mem B.property hi]

theorem unequal_count (ha : 3 ≤ a) (h : 2*a < N) :
    Nat.card {ρ : Partition N // sizes ρ = {a,N-a}} = N.choose a := by
  let A := powersetCard a (univ : Finset (Fin N))
  have hd (B : A) : B.val.card = a := (mem_powersetCard.mp B.property).2
  have exists_pair (B : A) : ∃ ρ : {ρ : Partition N // sizes ρ = {a,N-a}},
      ρ.val.val.parts = {B.val,B.valᶜ} := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.val.card by rw [hd]; omega)
    let b : pointed i := ⟨B.val,hi,by rw [hd]; omega,by
      rw [card_compl,Fintype.card_fin,hd]; omega⟩
    have hs := sizes_pair (splitOff i b) B.val rfl
    rw [hd B] at hs
    exact ⟨⟨_,hs⟩,rfl⟩
  choose f hf using exists_pair
  have hi : Function.Injective f := by
    intro B D e
    have hB : B.val ∈ (f D).val.val.parts := by
      rw [← e,hf]
      exact mem_insert_self _ _
    rw [hf,mem_insert,mem_singleton] at hB
    rcases hB with hB | hB
    · exact Subtype.ext hB
    have he := congrArg Finset.card hB
    rw [card_compl,Fintype.card_fin,hd,hd] at he
    omega
  have hs : Function.Surjective f := by
    rintro ⟨ρ,hρ⟩
    have hc : count ρ = 2 := by rw [← size_count,hρ]; simp
    have hm : a ∈ sizes ρ := by rw [hρ]; simp
    obtain ⟨B,_,hB⟩ := Multiset.mem_map.mp hm
    obtain ⟨i,hi⟩ := ρ.val.nonempty_of_mem_parts B.property
    let D : A := ⟨B.val,mem_powersetCard.mpr ⟨subset_univ _,hB⟩⟩
    refine ⟨D,Subtype.ext (Subtype.ext (Finpartition.ext ?_))⟩
    change (f D).val.val.parts = ρ.val.parts
    rw [hf,double_parts ρ hc i,ρ.val.part_eq_of_mem B.property hi]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card,
    Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

end NcCubic.Paper.Fermat
