/- The full block rank condition and the exclusion of the Euler vector
together give the complement of the top degeneracy equations. -/
module
public import NcCubic.DegeneracyPolynomials
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public noncomputable section
namespace NcCubic.BlockRank
open MvPolynomial Matrix Degeneracy
open scoped Classical
variable {k m : ℕ} {F : Poly k m} {x : Space k m}

private theorem eval_radial (F : Poly k m) (x : Space k m) (t : Fin k) :
    eval x (radial (partials F) X t) = grad F x t ⬝ᵥ block x t := by
  rw [dotProduct_comm]
  simp [radial, partials, dotProduct, grad, block]

private theorem full_of_product {I : Finset (Fin k)} {u : Choice k}
    (hp : ∏ s ∈ I, eval x (partials F s (u s)) ≠ 0) (s : Fin k) (hs : s ∈ I) :
    grad F x s ≠ 0 := by
  intro h
  exact hp (Finset.prod_eq_zero hs (congrFun h (u s)))

/-- The regular locus is covered by precisely the principal opens of the
equations cutting out the top degeneracy locus. For a cubic the degree
is 2k+1. No smoothness or splitting of F is needed for this pointwise test. -/
theorem regularAt_iff_equation :
    RegularAt F x ↔ ∃ a : Index k m k, eval x (equation F k a) ≠ 0 := by
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have herase (t : Fin k) : k = (Finset.univ.erase t).card + 1 := by
    rw [Finset.card_erase_add_one (Finset.mem_univ _)]
    exact hcard.symm
  constructor
  · rintro ⟨hg, hx⟩
    choose u hu using fun s => Function.ne_iff.mp (hg s)
    have hp (I : Finset (Fin k)) : ∏ s ∈ I, eval x (partials F s (u s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hu s
    by_cases hc : ∀ j, x (.inr j) = 0
    · have hr : ¬∀ t, grad F x t ⬝ᵥ block x t = 0 := by
        intro h
        exact hx ((mem_sharp_range _ _).mpr ⟨hc, fun t => by rw [ite_eq_right (hg t)]; exact h t⟩)
      obtain ⟨t, ht⟩ := not_forall.mp hr
      refine ⟨.inr (.inr ⟨t, ⟨_, Finset.Subset.refl _, herase t⟩, u⟩), ?_⟩
      rw [equation, map_mul, eval_radial, map_prod]
      exact mul_ne_zero ht (hp _)
    · obtain ⟨j, hj⟩ := not_forall.mp hc
      refine ⟨.inl (j, ⟨Finset.univ, Finset.Subset.refl _, hcard⟩, u), ?_⟩
      rw [equation, map_mul, eval_X, map_prod]
      exact mul_ne_zero hj (hp _)
  · rintro ⟨(⟨j, ⟨I, hI, hi⟩, u⟩ | ⟨t, i, ⟨I, hI, hi⟩, u⟩ | ⟨t, ⟨I, hI, hi⟩, u⟩), h⟩
    · have he := Finset.eq_of_subset_of_card_le hI (hi.trans hcard.symm).ge
      subst I
      rw [equation, map_mul, eval_X, map_prod] at h
      exact ⟨fun s => full_of_product (right_ne_zero_of_mul h) s (Finset.mem_univ _),
        fun hx => left_ne_zero_of_mul h (((mem_sharp_range _ _).mp hx).1 j)⟩
    · have := Finset.card_le_card hI
      have := herase t
      omega
    · have he := Finset.eq_of_subset_of_card_le hI (by have := herase t; omega)
      subst I
      rw [equation, map_mul, eval_radial, map_prod] at h
      have hr := left_ne_zero_of_mul h
      have ht : grad F x t ≠ 0 := by
        intro h0
        exact hr (by rw [h0, zero_dotProduct])
      constructor
      · intro s
        by_cases hs : s = t
        · exact hs.symm ▸ ht
        · exact full_of_product (right_ne_zero_of_mul h) s (Finset.mem_erase.mpr
            ⟨hs, Finset.mem_univ _⟩)
      · intro hx
        have hz := ((mem_sharp_range _ _).mp hx).2 t
        rw [ite_eq_right ht] at hz
        exact hr hz

/-- Each regular point of a cubic admits a homogeneous principal-open
neighbourhood consisting entirely of regular points. -/
theorem RegularAt.principal_open (hx : RegularAt F x) (hF : F.IsHomogeneous 3) :
    ∃ D : Poly k m, D.IsHomogeneous (2*k+1) ∧ eval x D ≠ 0 ∧
      ∀ y, eval y D ≠ 0 → RegularAt F y := by
  obtain ⟨a, ha⟩ := regularAt_iff_equation.mp hx
  exact ⟨equation F k a, equation_degree hF k a, ha,
    fun _ hy => regularAt_iff_equation.mpr ⟨a, hy⟩⟩

/-- Ordinary openness follows by continuity of the same polynomials. -/
theorem isOpen_regularAt (F : Poly k m) : IsOpen {x | RegularAt F x} := by
  rw [show {x | RegularAt F x} = ⋃ a : Index k m k, {x | eval x (equation F k a) ≠ 0} from
    Set.ext fun _ => by rw [Set.mem_iUnion]; exact regularAt_iff_equation]
  exact isOpen_iUnion fun _ => isOpen_ne.preimage (continuous_eval _)

/-- On the full block rank locus the Euler direction being outside
the image is an open condition. -/
theorem isOpen_outside_on_full (F : Poly k m) :
    IsOpen {x : {x : Space k m // ∀ s, grad F x s ≠ 0} |
      x.val ∉ (sharp m (grad F x.val)).range} := by
  convert (isOpen_regularAt F).preimage continuous_subtype_val using 1
  ext x
  exact (and_iff_right x.property).symm

end NcCubic.BlockRank
