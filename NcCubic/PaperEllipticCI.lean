/- The homogeneous complete intersections X and D. Either summand is
a regular section on X. Adjunction identifies its anticanonical degree. -/
module

public import NcCubic.PaperEllipticPfaffian
public import NcCubic.JoinContainment

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CriticalCover
open Join (slot)
open Geometry.CanonicalHypersurface (equationIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)

abbrev cubic : GrIdeal Coord := equationIdeal (equation g) (degree hg)

def planeMap (s : Fin 2) : S →ₐ[ℂ] T :=
  aeval (fun a => Sum.elim (fun p => if p.1 = s then X p.2 else 0) Fin.elim0 a)

theorem planeMap_term (g : Forms) (s : Fin 2) :
    planeMap s (term g s) = g s := by
  rw [planeMap,term,aeval_rename]
  simp [Function.comp_def,slot]

include hg in
theorem planeMap_other {s t : Fin 2} (h : s ≠ t) :
    planeMap s (term g t) = 0 := by
  rw [planeMap,term,aeval_rename]
  have hz : (g t).coeff 0 = 0 := (ternary_degree hg t).coeff_eq_zero (by simp)
  simp only [Function.comp_def,slot,Sum.elim_inl,ite_eq_right h.symm]
  change aeval (0 : Fin 3 → T) (g t) = 0
  rw [aeval_zero]
  simp [constantCoeff,hz]

include hg in
theorem term_prime (s : Fin 2) : Prime (term g s) :=
  Join.prime_rename (Join.slot_inj s) (ternary_prime hg s)

theorem sum_span :
    (divisor hg).toIdeal = Ideal.span {term g 0} ⊔ Ideal.span {term g 1} := by
  change Ideal.span (Set.range (term g)) = _
  rw [← Ideal.span_union]
  congr 1
  ext x
  simp [Fin.exists_fin_two,eq_comm,or_comm]

theorem cubic_span (s : Fin 2) :
    (divisor hg).toIdeal = (cubic hg).toIdeal ⊔ Ideal.span {term g s} := by
  rw [sum_span]
  change _ = Ideal.span {equation g} ⊔ _
  apply eq_of_forall_ge_iff
  intro I
  rw [sup_le_iff,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,equation_eq]
  constructor
  · rintro ⟨h₀,h₁⟩
    refine ⟨I.add_mem h₀ h₁,?_⟩
    fin_cases s
    · exact h₀
    · exact h₁
  · rintro ⟨h,h'⟩
    fin_cases s
    · exact ⟨h',by simpa using I.sub_mem h h'⟩
    · exact ⟨by simpa using I.sub_mem h h',h'⟩

include hg

theorem term_not_dvd {s t : Fin 2} (h : s ≠ t) : ¬term g s ∣ term g t := by
  intro hd
  have he := map_dvd (planeMap t) hd
  rw [planeMap_other hg h.symm,planeMap_term,zero_dvd_iff] at he
  exact (ternary_prime hg t).ne_zero he

theorem regular_term (s : Fin 2) :
    IsRegular (Ideal.Quotient.mk (cubic hg).toIdeal (term g s)) := by
  have : (cubic hg).toIdeal.IsPrime :=
    (Ideal.span_singleton_prime (prime hg).ne_zero).mpr (prime hg)
  rw [isRegular_iff_mem_nonZeroDivisors]
  apply mem_nonZeroDivisors_of_ne_zero
  rw [Ne,Ideal.Quotient.eq_zero_iff_mem]
  change term g s ∉ Ideal.span {equation g}
  rw [Ideal.mem_span_singleton]
  intro hd
  have he := ((prime hg).associated_of_dvd (term_prime hg s) hd).symm.dvd
  rw [equation_eq] at he
  fin_cases s
  · exact term_not_dvd hg (show (0 : Fin 2) ≠ 1 by decide) ((dvd_add_right dvd_rfl).mp he)
  · exact term_not_dvd hg (show (1 : Fin 2) ≠ 0 by decide) ((dvd_add_left dvd_rfl).mp he)

theorem cubic_ci : CompleteIntersection (cubic hg) [3] := by
  refine ⟨[(equation g,3)],rfl,?_,Ideal.ofList_singleton _,?_⟩
  · simp [degree hg]
  · change RingTheory.Sequence.IsRegular S [equation g]
    constructor
    · rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff,isSMulRegular_iff_right_eq_zero_of_smul]
      intro x hx
      exact (mul_eq_zero.mp hx).resolve_left (prime hg).ne_zero
    · rw [smul_eq_mul,Ideal.mul_top,Ideal.ofList_singleton]
      exact ((Ideal.span_singleton_prime (prime hg).ne_zero).mpr (prime hg)).ne_top.symm

theorem divisor_ci : CompleteIntersection (divisor hg) [3,3] := by
  obtain ⟨fs,hds,hh,hi,hr⟩ := cubic_ci hg
  refine ⟨fs ++ [(term g 0,3)],by simp [hds],?_,?_,?_⟩
  · intro a ha
    rw [List.mem_append,List.mem_singleton] at ha
    obtain ha | rfl := ha
    · exact hh a ha
    · exact ⟨show 0 < 3 by decide,term_degree hg 0⟩
  · rw [List.map_append,List.map_singleton,Ideal.ofList_append,Ideal.ofList_singleton,
      hi,← cubic_span]
  · rw [List.map_append,List.map_singleton]
    constructor
    · rw [ResidualZero.weak_append,hi]
      exact ⟨hr.toIsWeaklyRegular,regular_term hg 0⟩
    · rw [smul_eq_mul,Ideal.mul_top,Ideal.ofList_append,Ideal.ofList_singleton,hi,← cubic_span]
      refine Ne.symm (ne_top_of_le_ne_top (RingHom.ker_ne_top (aeval (0 : Coord → ℂ)
        (R := ℂ))) ?_)
      change Ideal.span (Set.range (term g)) ≤ _
      rw [Ideal.span_le,Set.range_subset_iff]
      exact fun s => Join.origin_zero (by decide) (term_degree hg s)

theorem anticanonical : DualizingTwist (cubic hg) [3] (-3) := by
  have h := (cubic_ci hg).dualizing
  norm_num [Coord,BlockIndex] at h
  exact h

end NcCubic.Paper.Split
