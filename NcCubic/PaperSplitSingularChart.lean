/- The singular scheme of the split divisor on a chart belonging to
one of its two plane cubics. The chart tests include nonreduced rings. -/
module
public import NcCubic.PaperEllipticSingular
public import NcCubic.PaperSplitSingularLength

@[expose] public noncomputable section

namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry
open Degeneracy hiding equation partials
open DegeneracySupport (chart_cut radial_iff)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Singular
variable {g : Forms} (hg : ResidualZero.FixedSmooth g)
  {s t : Fin 2} (hst : s ≠ t) (i : Fin 3)
  {R : Type} [CommRing R] (φ : S →+* R)

include hst in
theorem minors_iff :
    (∀ j, φ (minors g j) = 0) ↔
      ∀ a b, φ (pderiv (slot s a) (equation g)) * φ (pderiv (slot t b) (equation g)) = 0 := by
  simp only [minors, map_mul, Prod.forall]
  fin_cases s <;> fin_cases t
  · exact (hst rfl).elim
  · rfl
  · constructor <;> intro h a b <;> rw [mul_comm] <;> exact h b a
  · exact (hst rfl).elim

include hg in
/-- A normalized coordinate forces the gradient of its block to
generate the unit ideal, even over a ring with nilpotents. -/
theorem normal (hx : φ (X (slot s i)) = 1) :
    ∃ c : Fin 3 → R, ∑ j, c j * φ (pderiv (slot s j) (equation g)) = 1 := by
  have hx' : X i ∈ (gradientIdeal (g s)).radical := by
    rw [JacobianAlgebra.radical (ternary_degree hg s) (ternary_isolated hg s),
      mem_vanishingIdeal_singleton_iff]
    simp
  obtain ⟨n, hn⟩ := hx'
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
  let ψ := φ.comp (rename (slot s)).toRingHom
  refine ⟨fun j => ψ (c j), ?_⟩
  simp only [partials]
  simpa only [map_sum, map_mul, map_pow, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_X, hx, one_pow] using congrArg ψ hc

include hg hst in
theorem minors_iff_transverse (hx : φ (X (slot s i)) = 1) :
    (∀ j, φ (minors g j) = 0) ↔ ∀ b, φ (pderiv (slot t b) (equation g)) = 0 := by
  rw [minors_iff hst φ]
  constructor
  · intro h b
    obtain ⟨c, hc⟩ := normal hg i φ hx
    rw [← one_mul (φ _), ← hc, Finset.sum_mul]
    exact Finset.sum_eq_zero fun a _ => by rw [mul_assoc, h, mul_zero]
  · intro h a b
    rw [h, mul_zero]

include hg hst in
theorem equations_iff (hx : φ (X (slot s i)) = 1) :
    (∀ r, φ (term g r) = 0) ∧ (∀ j, φ (minors g j) = 0) ↔
      φ (term g s) = 0 ∧ ∀ b, φ (rename (slot t) (pderiv b (g t))) = 0 := by
  rw [minors_iff_transverse hg hst i φ hx]
  simp only [partials]
  refine ⟨fun h => ⟨h.1 s, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  intro r
  by_cases hr : r = s
  · exact hr.symm ▸ h.1
  have hrt : r = t := by omega
  subst r
  rw [← plane_eq, ← radial_iff (planes hg) φ (center_zero φ)]
  apply Finset.sum_eq_zero
  intro a _
  apply mul_eq_zero_of_right
  change φ (pderiv (slot t a) (equation g)) = 0
  rw [partials]
  exact h.2 a

include hst

/-- In the divisor itself the singular subscheme is cut out by the
three partials of the opposite cubic, as an equality of ideals. -/
theorem chart_ideal :
    (singular hg).ideal (chart (slot s i)) =
      (D hg).ideal (chart (slot s i)) ⊔
      Ideal.span (Set.range fun b =>
        normalize (slot s i) (rename (slot t) (pderiv b (g t)))) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [singular, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, sup_le_iff, sup_le_iff,
    chart_cut (minors g), minors_iff_transverse hg hst i _ (test_coord _ _), Ideal.span_le,
    Set.range_subset_iff]
  simp only [partials, test, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- In the ambient chart it suffices to add the equation of the
chosen plane cubic. The opposite cubic follows from Euler's formula. -/
theorem chart_generators :
    (singular hg).ideal (chart (slot s i)) =
      Ideal.span {normalize (slot s i) (term g s)} ⊔
      Ideal.span (Set.range fun b =>
        normalize (slot s i) (rename (slot t) (pderiv b (g t)))) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [singular, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, sup_le_iff, sup_le_iff,
    D, chart_cut, chart_cut, equations_iff hg hst i _ (test_coord _ _),
    Ideal.span_singleton_le_iff_mem, Ideal.span_le, Set.range_subset_iff]
  simp only [test, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rfl

end Singular
end NcCubic.Paper.Split
