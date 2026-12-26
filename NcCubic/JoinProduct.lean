/- Products of irreducible affine cones, via polynomial substitution on each factor. -/
module
public import NcCubic.CubicLocus

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial
open scoped Classical

variable {σ : Type} (S : Set σ)

def splice (x y : σ → ℂ) : σ → ℂ := fun a => if a ∈ S then x a else y a

@[simp] theorem splice_self (x : σ → ℂ) : splice S x x = x := by
  funext i
  simp [splice]

theorem splice_flip (x y : σ → ℂ) : splice Sᶜ x y = splice S y x := by
  funext i
  simp [splice]

def freeze (x : σ → ℂ) (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  bind₁ (fun i => if i ∈ S then C (x i) else X i) f

theorem freeze_eval (x y : σ → ℂ) (f : MvPolynomial σ ℂ) :
    aeval y (freeze S x f) = aeval (splice S x y) f := by
  rw [freeze, aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ S <;> simp [splice, hi]

variable {P Q : Set (σ → ℂ)}

/-- Disjoint sets of coordinate constraints preserve irreducibility.
For a vanishing product f*g on P × Q, specialize the second variable,
then use the first factor to separate f and g at different first coordinates. -/
theorem prime_inter (h0 : (0 : σ → ℂ) ∈ P ∩ Q)
    (hp : (vanishingIdeal ℂ P).IsPrime) (hq : (vanishingIdeal ℂ Q).IsPrime)
    (h : ∀ x ∈ P, ∀ y ∈ Q, splice S x y ∈ P ∩ Q) :
    (vanishingIdeal ℂ (P ∩ Q)).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro ht
    have hm : (1 : MvPolynomial σ ℂ) ∈ vanishingIdeal ℂ (P ∩ Q) := by rw [ht]; trivial
    simpa using mem_vanishingIdeal_iff.mp hm 0 h0
  intro f g hfg
  rw [mem_vanishingIdeal_iff] at hfg
  rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  by_contra! hn
  obtain ⟨⟨u,hu,hfu⟩,v,hv,hgv⟩ := hn
  have he : freeze S u f * freeze S v g ∈ vanishingIdeal ℂ Q := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    have hy' : freeze Sᶜ y f * freeze Sᶜ y g ∈ vanishingIdeal ℂ P := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      simpa only [map_mul, freeze_eval, splice_flip] using hfg _ (h x hx y hy)
    rw [map_mul, freeze_eval, freeze_eval]
    rcases hp.mem_or_mem hy' with hl|hr
    · exact mul_eq_zero_of_left (by
        simpa only [freeze_eval, splice_flip] using mem_vanishingIdeal_iff.mp hl _ hu.1) _
    · exact mul_eq_zero_of_right _ (by
        simpa only [freeze_eval, splice_flip] using mem_vanishingIdeal_iff.mp hr _ hv.1)
  rcases hq.mem_or_mem he with hl|hr
  · exact hfu (by simpa only [freeze_eval, splice_self] using mem_vanishingIdeal_iff.mp hl _ hu.2)
  · exact hgv (by simpa only [freeze_eval, splice_self] using mem_vanishingIdeal_iff.mp hr _ hv.2)

variable {ι : Type} (p : ι → MvPolynomial σ ℂ)

/-- Equations in independent coordinate subspaces. -/
structure Independent (p : ι → MvPolynomial σ ℂ) (B : ι → Set σ) : Prop where
  homogeneous : ∀ i, ∃ d : ℕ, 0 < d ∧ (p i).IsHomogeneous d
  prime : ∀ i, Prime (p i)
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)
  depends : ∀ i (x y : σ → ℂ), Set.EqOn x y (B i) → aeval x (p i) = aeval y (p i)

def locus (I : Finset ι) : Set (σ → ℂ) := {x | ∀ i ∈ I, aeval x (p i) = 0}

variable {p} {B : ι → Set σ} (h : Independent p B)

include h in
theorem Independent.origin (I : Finset ι) : 0 ∈ locus p I := by
  intro i _
  obtain ⟨d,hd,hp⟩ := h.homogeneous i
  have hz : (p i).coeff 0 = 0 := hp.coeff_eq_zero (by simpa using hd.ne)
  simpa [aeval_zero, constantCoeff] using hz


def cone (I : Finset ι) : Ideal (MvPolynomial σ ℂ) := vanishingIdeal ℂ (locus p I)

theorem cone_eq [Finite σ] (I : Finset ι) :
    cone (p := p) I = (Ideal.span (p '' (I : Set ι))).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span, cone]
  congr 1
  ext x
  simp [locus]

namespace Independent
include h

theorem separate {i : ι} {I : Finset ι} (hi : i ∉ I) (x y : σ → ℂ) (hy : y ∈ locus p I) :
    splice (B i) x y ∈ locus p I := by
  intro j hj
  have hd := h.disjoint (i := i) (j := j) (by rintro rfl; contradiction)
  rw [h.depends j _ y]
  · exact hy j hj
  · intro a ha
    simp [splice, show a ∉ B i from fun ha' => Set.disjoint_left.mp hd ha' ha]

theorem splice_eval (i : ι) (x y : σ → ℂ) :
    aeval (splice (B i) x y) (p i) = aeval x (p i) :=
  h.depends i _ _ fun a ha => by simp [splice, ha]

theorem prime_cone [Finite σ] (I : Finset ι) : (cone (p := p) I).IsPrime := by
  induction I using Finset.induction_on with
  | empty =>
    rw [cone_eq]
    simp
    infer_instance
  | @insert i I hi ih =>
    have he : locus p (insert i I) = locus p {i} ∩ locus p I := by
      ext x
      simp [locus]
    have hp : (cone (p := p) {i}).IsPrime := by
      rw [cone_eq, Finset.coe_singleton, Set.image_singleton]
      have hpi := (Ideal.span_singleton_prime (h.prime i).ne_zero).mpr (h.prime i)
      rw [hpi.radical]
      exact hpi
    rw [cone, he]
    apply prime_inter (B i) ⟨h.origin _,h.origin _⟩ hp ih
    intro x hx y hy
    refine ⟨?_, h.separate hi x y hy⟩
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    rw [h.splice_eval]
    exact hx j (Finset.mem_singleton_self _)

theorem strict {i : ι} {I : Finset ι} (hi : i ∉ I) :
    cone (p := p) I < cone (p := p) (insert i I) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro f hf
    rw [cone, mem_vanishingIdeal_iff] at hf ⊢
    exact fun x hx => hf x fun j hj => hx j (Finset.mem_insert_of_mem hj)
  · intro hle
    have hm : p i ∈ cone (p := p) (insert i I) :=
      mem_vanishingIdeal_iff.mpr fun _ hx => hx i (Finset.mem_insert_self _ _)
    apply (h.prime i).ne_zero
    apply MvPolynomial.funext
    intro x
    have hz := mem_vanishingIdeal_iff.mp (hle hm) _ (h.separate hi x 0 (h.origin I))
    rw [h.splice_eval] at hz
    simpa using hz

theorem height_lower [Finite σ] (I : Finset ι) :
    I.card ≤ (cone (p := p) I).height := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have := h.prime_cone I
    have := h.prime_cone (insert i I)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime (h.strict hi))


theorem height [Finite σ] (I : Finset ι) : (cone (p := p) I).height = I.card := by
  refine le_antisymm ?_ (h.height_lower I)
  let s := I.image p
  have he : (Ideal.span (s : Set (MvPolynomial σ ℂ))).radical = cone (p := p) I := by
    rw [cone_eq]
    simp only [s, Finset.coe_image]
  have hp : cone (p := p) I ∈ (Ideal.span (s : Set (MvPolynomial σ ℂ))).minimalPrimes := by
    refine ⟨⟨h.prime_cone I, he ▸ Ideal.le_radical⟩, ?_⟩
    intro q hq _
    rw [← he]
    exact (Ideal.radical_mono hq.2).trans hq.1.radical.le
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans
    (by exact_mod_cast Finset.card_image_le)

end Independent
end NcCubic.Join
