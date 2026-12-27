/- Counts of the admissible integer partitions in the table.
Separating the shapes which use the smallest allowed part gives
a recursion without enumerating all compositions. -/
module
public import NcCubic.PaperFermatStackShape
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace NcCubic.Paper.Fermat.Table
open Finset
set_option maxHeartbeats 430000

abbrev Bounded (m n : ℕ) :=
  {p : Nat.Partition n // ∀ i ∈ p.parts, m ≤ i}

variable {m n : ℕ}

noncomputable def eraseFirst (hm : 1 ≤ m) (h : m ≤ n) :
    {p : Bounded m n // m ∈ p.val.parts} ≃ Bounded m (n-m) := by
  let e := Nat.Partition.partitionWithPartEquiv hm h
  refine ⟨fun p => ⟨e ⟨p.val.val,p.property⟩,?_⟩,
    fun q => ⟨⟨(e.symm q.val).val,?_⟩,(e.symm q.val).property⟩,
    fun p => ?_,fun q => ?_⟩
  · intro i hi
    rw [show (e _).parts = _ from Nat.Partition.partitionWithPartEquiv_apply_parts hm h _] at hi
    exact p.val.property i (p.val.val.parts.erase_subset m hi)
  · intro i hi
    rw [show (e.symm _).val.parts = _ from
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts hm h _] at hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    exact q.property i hi
  · have he := congrArg Subtype.val (e.symm_apply_apply ⟨p.val.val,p.property⟩)
    exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext (e.apply_symm_apply q.val)

noncomputable def skipFirst (m n : ℕ) :
    {p : Bounded m n // m ∉ p.val.parts} ≃ Bounded (m+1) n := by
  refine ⟨fun p => ⟨p.val.val,fun i hi => ?_⟩,
    fun q => ⟨⟨q.val,fun i hi => Nat.le_of_succ_le (q.property i hi)⟩,?_⟩,
    fun _ => rfl,fun _ => rfl⟩
  · have h : m ≠ i := fun e => p.property (e.symm ▸ hi)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (p.val.property i hi) h)
  · exact fun h => (Nat.not_succ_le_self m) (q.property m h)

theorem bounded_rec (hm : 1 ≤ m) (h : m ≤ n) :
    Nat.card (Bounded m n) =
      Nat.card (Bounded m (n-m)) + Nat.card (Bounded (m+1) n) := by
  let e := (Equiv.sumCompl (fun p : Bounded m n => m ∈ p.val.parts)).symm.trans
    (Equiv.sumCongr (eraseFirst hm h) (skipFirst m n))
  rw [Nat.card_congr e,Nat.card_sum]

theorem bounded_zero (m : ℕ) : Nat.card (Bounded m 0) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨default,by simp⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

theorem bounded_small (hn : 0 < n) (h : n < m) : Nat.card (Bounded m n) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro p
  have he : p.val.parts = 0 := Multiset.eq_zero_of_forall_notMem fun i hi =>
    h.not_ge ((p.property i hi).trans (Nat.Partition.le_of_mem_parts hi))
  have := p.val.parts_sum
  rw [he,Multiset.sum_zero] at this
  omega

def shapes : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => if n = 0 then 1 else 0
  | r+1, m, n =>
    if n = 0 then 1 else if n < m then 0 else shapes r m (n-m) + shapes r (m+1) n

theorem shapes_eq (r m n : ℕ) (hm : 1 ≤ m) (hr : 2*n+1 ≤ r+m) :
    shapes r m n = Nat.card (Bounded m n) := by
  induction r generalizing m n with
  | zero =>
    rw [shapes]
    split
    next h => subst n; exact (bounded_zero m).symm
    next h => exact (bounded_small (by omega) (by omega)).symm
  | succ r ih =>
    rw [shapes]
    split
    next h => subst n; exact (bounded_zero m).symm
    split
    next h => exact (bounded_small (by omega) h).symm
    next h =>
      rw [bounded_rec hm (le_of_not_gt h),ih m (n-m) hm (by omega),
        ih (m+1) n (by omega) (by omega)]

theorem shapeCard (n : ℕ) : Nat.card (Shapes n) = shapes (2*n) 3 n := by
  rw [shapes_eq (2*n) 3 n (by decide) (by omega)]
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (by intro p; simp [Nat.Partition.restricted])

theorem shape_rows :
    [5,6,7,8,9,10,11,12].map (fun n => Nat.card (Shapes n)) = [1,2,2,3,4,5,6,9] := by
  trans [5,6,7,8,9,10,11,12].map (fun n => shapes (2*n) 3 n)
  · exact List.map_congr_left fun n _ => shapeCard n
  decide

end NcCubic.Paper.Fermat.Table
