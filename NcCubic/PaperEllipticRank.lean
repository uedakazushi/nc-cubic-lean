/- The singular locus on the standard affine charts of D. Both
directions are tested at arbitrary primes. -/
module

public import NcCubic.PaperEllipticCI
public import NcCubic.PaperEllipticJacobian

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry ResidualZero
open Degeneracy (coords values)
open DegeneracySupport (OffBlock off_of_critical critical_of_off)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : FixedSmooth g) {L : Type} [Field L] [Algebra ℂ L] (φ : S →ₐ[ℂ] L)

include hg in
theorem rank_iff :
    FullRank (term g) φ ↔ ∀ s, ¬OffBlock (coords φ.toRingHom) s := by
  classical
  constructor
  · intro hr s hx
    have hc := critical_of_off (planes hg) φ.toRingHom (center_zero φ.toRingHom) s hx
    have he := hr (fun t => if t = s then 1 else 0) (by
      rintro (⟨t,i⟩ | j)
      · simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        by_cases ht : t = s
        · subst t
          change φ (pderiv (slot s i) (term g s)) = 0
          rw [dterm,← partials]
          exact hc i
        · rw [show pderiv (.inl (t,i)) (term g s) = _ from dterm_other g ht i,map_zero]
      · exact Fin.elim0 j) s
    simp at he
  · intro hx c hc s
    by_contra hn
    apply hx s
    apply off_of_critical (planes hg) φ.toRingHom (center_zero φ.toRingHom) s
    intro i
    have he := hc (slot s i)
    rw [Finset.sum_eq_single s] at he
    · rw [dterm,← partials] at he
      exact (mul_eq_zero.mp he).resolve_left hn
    · intro t _ ht
      rw [dterm_other g ht.symm,map_zero,mul_zero]
    · simp


variable (a : Coord)

include hg in
theorem slice_rank (hz : ∀ i, φ (sliceForms (term g) a i) = 0) :
    FullRank (sliceForms (term g) a) φ ↔ FullRank (term g) φ := by
  classical
  constructor
  · intro hs c hc i
    exact hs (Sum.elim c (fun _ => 0)) (fun j => by
      simpa [Fintype.sum_sum_type,sliceForms] using hc j) (.inl i)
  · intro hr c hc
    have hφ : φ (X a) = 1 := by
      have he : φ (X a - 1) = 0 := hz (.inr ())
      rwa [map_sub,map_one,sub_eq_zero] at he
    have hs : ∑ i, φ (X i) * ∑ j, c j * φ (pderiv i (sliceForms (term g) a j)) = 0 :=
      by simp [hc]
    simp_rw [Finset.mul_sum] at hs
    rw [Finset.sum_comm,Fintype.sum_sum_type] at hs
    have hzero (j : Fin 2) : ∑ i, φ (X i) *
        (c (.inl j) * φ (pderiv i (sliceForms (term g) a (.inl j)))) = 0 :=
      euler_pair φ _ (term_degree hg j) (hz (.inl j)) _
    have hz' : c (.inr ()) = 0 := by
      simp only [hzero,Finset.sum_const_zero,zero_add,Fintype.sum_unique] at hs
      simpa [sliceForms,pderiv_X,Pi.single_apply,hφ] using hs
    rintro (i | ⟨⟩)
    · refine hr (fun j => c (.inl j)) ?_ i
      intro b
      simpa [Fintype.sum_sum_type,sliceForms,hz'] using hc b
    · exact hz'

abbrev ideal (a : Coord) := slice (divisor hg) a
abbrev primeOver (q : Ideal (S ⧸ ideal hg a)) := q.comap (Ideal.Quotient.mk (ideal hg a))

theorem slice_zero (q : Ideal (S ⧸ ideal hg a)) :
    ideal hg a ≤ primeOver hg a q := by
  intro x hx
  change Ideal.Quotient.mk _ x ∈ q
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  exact q.zero_mem

theorem smooth_iff (q : Ideal (S ⧸ ideal hg a)) [q.IsPrime] :
    Algebra.IsSmoothAt ℂ q ↔
      ∀ s, ¬(∀ i, X (slot s i) ∈ primeOver hg a q) := by
  let r := sliceForms (term g) a
  have he : Ideal.span (Set.range r) = ideal hg a := slice_span _ _ rfl _
  have hd := slice_dim (divisor_ci hg) (d := 3) (by simp [BlockIndex,Coord]) a
    (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) (slice_zero hg a q))
  let ψ := image (ideal hg a) q
  have hz (i) : ψ (r i) = 0 := (image_zero _ _ _).mpr (slice_zero hg a q
    (he ▸ Ideal.subset_span (Set.mem_range_self _)))
  rw [jacobian _ _ he, slice_rank hg ψ a hz,rank_iff hg]
  · simp only [OffBlock,coords,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ψ,image_zero]
    rfl
  · rw [ideal,hd]
    norm_num [Coord,BlockIndex,Nat.card_eq_fintype_card]

end NcCubic.Paper.Split
