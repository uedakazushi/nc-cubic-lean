/- Rank strata account for all components in the unprojectivized
incidence space. Closed rank bounds and strict dimension drops rule
out the two possible directions of containment. -/
module
public import NcCubic.PaperRelativeOrigin

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open FermatDimensions TopologicalSpace

abbrev Index (N : ℕ) := Fin (N/3)
def count {N : ℕ} (i : Index N) := i.val + 1

theorem count_pos {N : ℕ} (i : Index N) : 1 ≤ count i := Nat.succ_pos _
theorem count_le {N : ℕ} (i : Index N) : 3*count i ≤ N := by
  have := i.isLt
  unfold count
  omega

variable {N : ℕ} (hN : 3 ≤ N)

theorem drops {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hl : 3*l ≤ N) :
    pairDimension N l < pairDimension N k := by
  have he := relativeDim_strictAnti hk hkl hl
  rw [← pairDimension_formula (k := k) (by omega) (by omega),← pairDimension_formula (by omega) hl] at he
  omega

theorem rank_lower {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hl : 3*l ≤ N) :
    ¬stratum N l ⊆ closure (stratum N k) := by
  intro h
  obtain ⟨x,hx⟩ := (stratum_irreducible (by omega) (by omega) hl).nonempty
  have hs : closure (stratum N k) ⊆ rankLE N (3*l-1) := by
    apply closure_minimal _ (rank_closed _ _)
    apply closed_suffices (locallyClosed_stratum (by omega) _) (rank_closed _ _)
    intro F P hF hy
    obtain ⟨b,hb⟩ := point_normal hF (show N = 3*k+(N-3*k) by omega) hy
    exact (rank_block_iff hb).mpr (by omega)
  exact hx.2.2 (hs (h hx))

theorem antichain (i j : Index N)
    (h : stratum N (count i) ⊆ closure (stratum N (count j))) : i = j := by
  have hi := count_pos i
  have hj := count_pos j
  have hi' := count_le i
  have hj' := count_le j
  rcases lt_trichotomy (count i) (count j) with hlt|he|hgt
  · have hd := topologicalKrullDim_le_of_subset h
    rw [stratum_dimension (by omega) hi hi',closure_dimension (by omega) hj hj'] at hd
    have hlt' := drops hi hlt hj'
    exact (not_lt_of_ge hd (by exact_mod_cast hlt')).elim
  · exact Fin.ext (Nat.succ.inj he)
  · exact (rank_lower hj hgt hi' h).elim

include hN in
theorem covered : total N ⊆ ⋃ i : Index N, closure (stratum N (count i)) := by
  apply closed_suffices (locallyClosed_total (by omega))
    (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  intro F P hF hx
  obtain ⟨hs,hp⟩ := (point_total P hF).mp hx
  by_cases hn : P = 0
  · subst P
    exact Set.mem_iUnion.mpr ⟨⟨0,by omega⟩,point_zero hN hF hs⟩
  · obtain ⟨k,m,hk,he,b,hb⟩ := exists_normal hF hs hp hn
    let i : Index N := ⟨k-1,by omega⟩
    exact Set.mem_iUnion.mpr ⟨i,subset_closure ((point_stratum hk hb hx _).mpr
      (show k = k-1+1 by omega))⟩

def piece (i : Index N) : Set (total N) := Subtype.val ⁻¹' stratum N (count i)
def component (i : Index N) : Set (total N) := closure (piece i)

theorem image_piece (i : Index N) : Subtype.val '' piece i = stratum N (count i) :=
  Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact Set.inter_subset_left)

theorem component_iff (i : Index N) (x : total N) :
    x ∈ component i ↔ x.val ∈ closure (stratum N (count i)) := by
  rw [component,closure_subtype,image_piece]

theorem piece_irreducible (i : Index N) : IsIrreducible (piece i) := by
  have hi := count_pos i
  have he := count_le i
  have hs := stratum_irreducible (by omega) hi he
  have : IrreducibleSpace (stratum N (count i)) := Subtype.irreducibleSpace hs
  let f := Set.inclusion (show stratum N (count i) ⊆ total N from Set.inter_subset_left)
  have hr : Set.range f = piece i := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x.val,hx⟩,rfl⟩⟩
  rw [← hr,← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image f
    (continuous_subtype_val.subtype_mk _).continuousOn

theorem piece_dimension (i : Index N) :
    topologicalKrullDim (piece i) = (pairDimension N (count i) : WithBot ℕ∞) := by
  have hi := count_pos i
  have he := count_le i
  rw [piece,topologicalKrullDim_preimage_val (total N) (stratum N (count i)) Set.inter_subset_left,
    stratum_dimension (by omega) hi he]

theorem component_dimension (i : Index N) :
    topologicalKrullDim (component i) = (pairDimension N (count i) : WithBot ℕ∞) := by
  refine le_antisymm ?_ ((piece_dimension i).ge.trans (topologicalKrullDim_le_of_subset subset_closure))
  have hi := count_pos i
  have he := count_le i
  rw [← closure_dimension (by omega) hi he]
  exact (Topology.IsEmbedding.subtypeVal.restrict (show Set.MapsTo Subtype.val
    (component i) (closure (stratum N (count i))) from
      fun x hx => (component_iff i x).mp hx)).isInducing.topologicalKrullDim_le

theorem unique (i j : Index N) (h : component i ⊆ component j) : i = j := by
  apply antichain
  intro x hx
  let y : total N := ⟨x,hx.1⟩
  exact (component_iff j y).mp (h (subset_closure (show y ∈ piece i from hx)))

include hN in
theorem contained (Z : Set (total N)) (hz : IsIrreducible Z) :
    ∃ i, Z ⊆ component i := by
  let hf := Set.finite_range (component (N := N))
  obtain ⟨W,hW,he⟩ := isIrreducible_iff_sUnion_isClosed.mp hz hf.toFinset
    (by
      intro W hW
      obtain ⟨i,rfl⟩ := hf.mem_toFinset.mp hW
      exact isClosed_closure)
    (by
      rw [hf.coe_toFinset]
      intro y _
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (covered hN y.property)
      exact ⟨_,Set.mem_range_self i,(component_iff i y).mpr hi⟩)
  obtain ⟨i,rfl⟩ := hf.mem_toFinset.mp hW
  exact ⟨i,he⟩

include hN in
theorem component_mem (i : Index N) : component i ∈ irreducibleComponents (total N) := by
  refine ⟨(piece_irreducible i).closure,?_⟩
  intro Z hz hs
  obtain ⟨j,hj⟩ := contained hN Z hz
  rw [unique i j (hs.trans hj)]
  exact hj

def components (hN : 3 ≤ N) : Index N ≃ irreducibleComponents (total N) :=
  Equiv.ofBijective (fun i => ⟨component i,component_mem hN i⟩) (by
    constructor
    · intro i j h
      exact unique i j (congrArg Subtype.val h).le
    · rintro ⟨Z,hZ⟩
      obtain ⟨i,hi⟩ := contained hN Z hZ.1
      exact ⟨i,Subtype.ext (Set.Subset.antisymm (hZ.2 (component_mem hN i).1 hi) hi)⟩)

end NcCubic.Paper.Relative
