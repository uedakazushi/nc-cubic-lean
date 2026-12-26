/- The transverse variables generate the ideal of E_s on X.
Their order filtration is read off from the homogeneous components
of a polynomial in the opposite block. -/
module

public import NcCubic.PaperEllipticCurves
public import StacksFrontier.RingTheory.AugmentationIdealGraded

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Triple (R : Type) [CommRing R] := MvPolynomial (Fin 3) R

def varIdeal (R : Type) [CommRing R] := Ideal.span (Set.range (X : Fin 3 → Triple R))

variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem varIdeal_three {v : Triple R} (hv : v.IsHomogeneous 3) : v ∈ varIdeal R ^ 3 :=
  mem_span_range_X_pow_of_mem_degreeGE (mem_degreeGE_of_isHomogeneous hv)

theorem coefficient_zero (u v : Triple R) (hv : v.IsHomogeneous 3) (hn : v ≠ 0)
    (h : u * v ∈ varIdeal R ^ 4) : constantCoeff u = 0 := by
  have hh := homogeneousComponent_sub_mem_degreeGE (mem_degreeGE_zero u)
  have hz := mul_mem_degreeGE hh (mem_degreeGE_of_isHomogeneous hv)
  have hm := add_mem hz (mem_degreeGE_of_mem_span_range_X_pow h)
  rw [sub_mul,sub_add_cancel,homogeneousComponent_zero] at hm
  have he : C (u.coeff 0) * v = 0 := by
    ext d
    rw [show (0 : Triple R).coeff d = 0 by simp]
    by_contra hd
    have hl := mem_degreeGE.mp hm d (mem_support_iff.mpr hd)
    exact hd ((hv.C_mul _).coeff_eq_zero (by omega))
  exact C_injective (Fin 3) R (((mul_eq_zero.mp he).resolve_right hn).trans (map_zero C).symm)

variable {g : Forms} (hg : ResidualZero.FixedSmooth g) {s t : Fin 2}

def transverse (t : Fin 2) : Ideal S := Ideal.span (Set.range fun i => X (slot t i))

include hg in
theorem term_order (t : Fin 2) : term g t ∈ transverse t ^ 3 := by
  have he : (varIdeal ℂ).map (rename (slot (m := 0) t)).toRingHom = transverse t := by
    rw [varIdeal,Ideal.map_span,← Set.range_comp]
    simp [transverse,Function.comp_def]
  rw [← he, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (varIdeal_three (ternary_degree hg t))

theorem equation_sum (g : Forms) (hst : s ≠ t) : equation g = term g s + term g t := by
  fin_cases s <;> fin_cases t <;> simp_all [equation_eq,add_comm]

theorem axis_span (hst : s ≠ t) :
    (axis hg s).toIdeal = (cubic hg).toIdeal ⊔ transverse t := by
  apply eq_of_forall_ge_iff
  intro I
  let φ := Ideal.Quotient.mk I
  have hr : I = RingHom.ker φ := Ideal.mk_ker.symm
  have hm : term g t ∈ transverse t :=
    (Ideal.pow_le_self (by decide : (3 : ℕ) ≠ 0)) (term_order hg t)
  rw [sup_le_iff]
  change _ ↔ Ideal.span {equation g} ≤ _ ∧ _
  rw [Ideal.span_singleton_le_iff_mem,equation_sum g hst,hr,axis_iff]
  constructor
  · rintro ⟨h,hx⟩
    have ht : transverse t ≤ RingHom.ker φ := by
      rw [transverse,Ideal.span_le,Set.range_subset_iff]
      exact hx t hst.symm
    exact ⟨(RingHom.ker φ).add_mem h (ht hm),ht⟩
  · rintro ⟨h,ht⟩
    refine ⟨?_,fun u hu i => ?_⟩
    · simpa using (RingHom.ker φ).sub_mem h (ht hm)
    · have : u = t := by omega
      subst u
      exact ht (Ideal.subset_span ⟨i,rfl⟩)

theorem sup_power (I J : Ideal S) (n : ℕ) : I ⊔ (I ⊔ J)^n = I ⊔ J^n := by
  let φ := Ideal.Quotient.mk I
  have h : I.map φ = ⊥ := by rw [Ideal.map_eq_bot_iff_le_ker]; exact (Ideal.mk_ker).ge
  have he : (I ⊔ (I ⊔ J)^n).map φ = (I ⊔ J^n).map φ := by
    simp only [Ideal.map_sup,Ideal.map_pow,h,bot_sup_eq]
  have hm := congrArg (Ideal.comap φ) he
  rw [Ideal.comap_map_of_surjective φ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective φ Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,
    show RingHom.ker φ = I from Ideal.mk_ker,sup_eq_left.mpr le_sup_left,
    sup_eq_left.mpr le_sup_left] at hm
  exact hm

theorem upper_bound (hst : s ≠ t) :
    (divisor hg).toIdeal ≤ (cubic hg).toIdeal ⊔ (axis hg s).toIdeal ^ 3 := by
  rw [cubic_span hg t,axis_span hg hst,sup_power]
  rw [sup_le_iff,Ideal.span_singleton_le_iff_mem]
  exact ⟨le_sup_left, (show transverse t ^ 3 ≤ (cubic hg).toIdeal ⊔ transverse t ^ 3 from le_sup_right)
    (term_order hg t)⟩

end NcCubic.Paper.Split
