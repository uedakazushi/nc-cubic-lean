/- Over a local ring, a base-point-free vector which splits as a sum
of vectors on the same line has a base-point-free summand. -/
module
public import NcCubic.PolarTuple
public import Mathlib.Algebra.BigOperators.Module

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open IsLocalRing
variable {ι A : Type} [CommRing A] [IsDomain A] {m : Ideal A} {v w p : ι → A}

theorem cancel_tuple {a b : A} (hv : v ≠ 0) (h : a • v = b • v) : a = b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ (show v i ≠ 0 from hi) (congrFun h i)

omit [IsDomain A] in
theorem FreeAway.scale (hv : FreeAway m v) {a : A} (ha : IsUnit a) : FreeAway m (a • v) := by
  rw [free_iff] at hv ⊢
  intro P hP hn
  obtain ⟨i,hi⟩ := hv P hP hn
  exact ⟨i,fun h => hi ((hP.mem_or_mem h).resolve_left
    (fun he => hP.ne_top (P.eq_top_of_isUnit_mem he ha)))⟩

variable (hd : (2 : ℕ∞) ≤ Module.depth A m A)

include hd in
theorem unit_factor (hv : FreeAway m v) (hw : FreeAway m w) (h : Parallel v w) :
    ∃ u : Aˣ, (u : A) • v = w := by
  obtain ⟨a,ha⟩ := factor hd hv h
  obtain ⟨b,hb⟩ := factor hd hw h.symm
  have he : b*a = 1 := by
    apply cancel_tuple (hv.ne (regular_element hd))
    rw [mul_smul,ha,hb,one_smul]
  exact ⟨⟨a,b,(mul_comm _ _).trans he,he⟩,ha⟩

variable [IsLocalRing A]

theorem select_part {κ : Type} (S : Finset κ) (u : κ → ι → A)
    (hd : (2 : ℕ∞) ≤ Module.depth A (maximalIdeal A) A)
    (hp : p ≠ 0) (hv : FreeAway (maximalIdeal A) v) (h : Parallel p v)
    (hu : ∀ i, Parallel p (u i)) (he : ∑ i ∈ S, u i = v) :
    ∃ i, FreeAway (maximalIdeal A) (u i) := by
  choose a ha using fun i => factor hd hv (Parallel.trans hp h.symm (hu i))
  have hone : ∑ i ∈ S, a i = 1 := by
    apply cancel_tuple (hv.ne (regular_element hd))
    rw [Finset.sum_smul,one_smul]
    simp only [ha,he]
  by_contra! hn
  have hm (i : κ) : a i ∈ maximalIdeal A := by
    rw [mem_maximalIdeal,mem_nonunits_iff]
    exact fun hunit => hn i (ha i ▸ hv.scale hunit)
  have hmem : (1 : A) ∈ maximalIdeal A := by
    rw [← hone]; exact (maximalIdeal A).sum_mem (fun i _ => hm i)
  exact (maximalIdeal.isMaximal A).ne_top ((maximalIdeal A).eq_top_of_isUnit_mem hmem isUnit_one)

end NcCubic.Paper.Polar
