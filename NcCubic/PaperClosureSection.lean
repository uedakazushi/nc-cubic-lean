/- A common parameter r, linear or cubic, gives the same disjoint-plane
specialization on every partial system. Primality and regularity lift in
any order. -/
module
public import NcCubic.PaperClosureDescent
public import StacksFrontier.RingTheory.Sequence.Regular.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Join RingTheory.Sequence
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ ι κ : Type}

structure AtInfinity (g : ι → RingOf σ) (r : RingOf σ) : Prop where
  cubic : ∀ i, (g i).IsHomogeneous 3
  pivot : ∃ d, 0 < d ∧ r.IsHomogeneous d ∧ r ≠ 0
  prime : ∀ I : Finset ι, (equations g I ⊔ Ideal.span {r}).IsPrime
  outside : ∀ I : Finset ι, ∀ i ∉ I, g i ∉ equations g I ⊔ Ideal.span {r}

theorem mem_equations (g : ι → RingOf σ) {I : Finset ι} {i : ι} (hi : i ∈ I) :
    g i ∈ equations g I := Ideal.subset_span ⟨i,hi,rfl⟩

theorem equations_le {g : ι → RingOf σ} {I : Finset ι} {J : Ideal (RingOf σ)}
    (h : ∀ i ∈ I, g i ∈ J) : equations g I ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

theorem congr_member {R : Type} [CommRing R] {J : Ideal R} {x y : R}
    (h : x-y ∈ J) : x ∈ J ↔ y ∈ J :=
  ⟨fun hx => by simpa using J.sub_mem hx h,fun hy => by simpa using J.add_mem h hy⟩

theorem specialization [Finite σ] {p : κ → RingOf σ} {B : κ → Set σ}
    (hp : Independent p B) (o : κ) (e : ι ↪ κ) (ho : ∀ i, e i ≠ o)
    (g : ι → RingOf σ) (hg : ∀ i, (g i).IsHomogeneous 3)
    (h : ∀ i, p o ∣ g i - p (e i)) : AtInfinity g (p o) := by
  have hcongr (J : Ideal (RingOf σ)) (ho : p o ∈ J) (i : ι) : g i ∈ J ↔ p (e i) ∈ J := by
    apply congr_member
    obtain ⟨b,hb⟩ := h i
    rw [hb]
    exact J.mul_mem_right _ ho
  have he (I : Finset ι) : equations g I ⊔ Ideal.span {p o} =
      equations p (insert o (I.map e)) := by
    apply le_antisymm
    · have hpo := mem_equations p (Finset.mem_insert_self o (I.map e))
      refine sup_le (equations_le fun i hi => ?_) (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr hpo))
      exact (hcongr _ hpo i).mpr (mem_equations p
        (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,hi,rfl⟩)))
    · have hpo : p o ∈ equations g I ⊔ Ideal.span {p o} :=
        Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      apply equations_le
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|he
      · exact hpo
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
      exact (hcongr _ hpo i).mp (Submodule.mem_sup_left (mem_equations _ hi))
  obtain ⟨d,hd,hpo⟩ := hp.homogeneous o
  refine ⟨hg,⟨d,hd,hpo,(hp.prime o).ne_zero⟩,?_,?_⟩
  · intro I
    rw [he]
    exact independent_prime hp _
  · intro I i hi
    rw [he,hcongr _ (mem_equations p (Finset.mem_insert_self _ _)) i]
    apply independent_outside hp
    simp [ho i,hi]

namespace AtInfinity
variable {g : ι → RingOf σ} {r : RingOf σ} (h : AtInfinity g r)
include h

theorem homogeneous (I : Finset ι) :
    (equations g I).IsHomogeneous (homogeneousSubmodule σ ℂ) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i,_,rfl⟩
  exact ⟨3,(mem_homogeneousSubmodule _ _).mpr (h.cubic i)⟩

theorem lift (I : Finset ι) : (equations g I).IsPrime ∧ r ∉ equations g I := by
  induction I using Finset.induction_on with
  | empty =>
    rw [equations_empty]
    obtain ⟨_,_,_,hne⟩ := h.pivot
    exact ⟨inferInstance,hne⟩
  | @insert i I hi ih =>
    obtain ⟨d,hd,hr,_⟩ := h.pivot
    have hc (x : RingOf σ) : r*x ∈ equations g (insert i I) → x ∈ equations g (insert i I) := by
      rw [equations_insert]
      exact cancel_after ih.1 ih.2 (h.prime I) (h.outside I i hi)
    have hp := prime_from_section (h.homogeneous _) hr hd (h.prime (insert i I)) hc
    refine ⟨hp,fun hm => hp.ne_top (eq_top_iff.mpr ?_)⟩
    intro x _
    exact hc x ((equations _ _).mul_mem_right x hm)

theorem not_mem (I : Finset ι) (i : ι) (hi : i ∉ I) : g i ∉ equations g I :=
  fun hm => h.outside I i hi (Submodule.mem_sup_left hm)

theorem strict {I : Finset ι} {i : ι} (hi : i ∉ I) :
    equations g I < equations g (insert i I) :=
  lt_of_le_not_ge (equations_le (fun _ hj => mem_equations _ (Finset.mem_insert_of_mem hj)))
    (fun hle => h.not_mem I i hi (hle (mem_equations _ (Finset.mem_insert_self _ _))))

theorem height [Finite σ] (I : Finset ι) : (equations g I).height = I.card := by
  apply le_antisymm
  · have := (h.lift I).1
    have hm : equations g I ∈ (Ideal.span (↑(I.image g) : Set (RingOf σ))).minimalPrimes := by
      rw [Finset.coe_image]
      change equations g I ∈ (equations g I).minimalPrimes
      rw [Ideal.minimalPrimes_eq_subsingleton_self]
      exact Set.mem_singleton _
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm).trans
      (by exact_mod_cast Finset.card_image_le)
  · induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have := (h.lift I).1
      have := (h.lift (insert i I)).1
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime (h.strict hi))

theorem regular_list (l : List ι) (hl : l.Nodup) :
    RingTheory.Sequence.IsRegular (RingOf σ) (l.map g) := by
  have he (t : List ι) : Ideal.ofList (t.map g) = equations g t.toFinset := by
    apply congrArg Ideal.span
    ext x
    simp
  constructor
  · apply (isWeaklyRegular_iff_forall_mul_mem _).mpr
    intro i hi y hy
    rw [← List.map_take,he,List.getElem_map] at hy
    rw [← List.map_take,he]
    have hi' : i < l.length := by simpa using hi
    have hn : l[i] ∉ (l.take i).toFinset := by
      rw [List.mem_toFinset]
      intro hm
      obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hm
      rw [List.getElem_take] at heq
      simp only [List.length_take,lt_min_iff] at hj
      exact hj.1.ne (hl.getElem_inj_iff.mp heq)
    exact ((h.lift _).1.mem_or_mem hy).resolve_left (h.not_mem _ _ hn)
  · rw [smul_eq_mul,Ideal.mul_top,he]
    exact Ne.symm (h.lift _).1.ne_top

end AtInfinity

theorem regular {n : ℕ} {g : Fin n → RingOf σ} {r : RingOf σ} (h : AtInfinity g r) :
    RingTheory.Sequence.IsRegular (RingOf σ) (List.ofFn g) := by
  simpa using h.regular_list (List.ofFn id) (List.nodup_ofFn.mpr Function.injective_id)

end NcCubic.Paper.Closure
