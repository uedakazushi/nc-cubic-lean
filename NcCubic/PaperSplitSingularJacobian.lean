/- Homogeneous minors and the ordinary affine Jacobian of the three
equations on a slice define the same ideal, including its nilpotents. -/
module
public import NcCubic.PaperSplitSingularChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Singular
open AlgebraicGeometry MvPolynomial
open Degeneracy hiding equation partials
open DegeneracySupport (chart_cut)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000

/-- Maximal minors of the Jacobian with rows dFₛ, dFₜ, d(Xₛᵢ - 1). -/
def sliceMinor (g : Forms) (s t : Fin 2) (i : Fin 3) (v : Fin 3 → Coord) : S :=
  Matrix.det (Matrix.of (fun r j : Fin 3 =>
    pderiv (v j) (![term g s, term g t, X (slot s i) - 1] r)))

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)
  {s t : Fin 2} (hst : s ≠ t) (i : Fin 3)
  {R : Type} [CommRing R] (φ : S →+* R)

include hst in
theorem sliceMinor_pair (a b : Fin 3) (ha : a ≠ i) :
    sliceMinor g s t i ![slot s a, slot t b, slot s i] =
      pderiv (slot s a) (equation g) * pderiv (slot t b) (equation g) := by
  have hia : (slot s i : Coord) ≠ slot s a := fun h => ha ((Join.slot_inj s h).symm)
  simp [sliceMinor, Matrix.det_fin_three, dterm_other g hst, dterm_other g hst.symm,
    dterm, partials, pderiv_X, Pi.single_apply, hia]

include hg hst in
theorem sliceMinor_iff (hx : φ (X (slot s i)) = 1) (hf : φ (term g s) = 0) :
    (∀ j, φ (minors g j) = 0) ↔ ∀ v, φ (sliceMinor g s t i v) = 0 := by
  constructor
  · intro h v
    have ht := (minors_iff_transverse hg hst i φ hx).mp h
    have hz (j : Coord) : φ (pderiv j (term g t)) = 0 := by
      rcases j with ⟨u, k⟩ | e
      · by_cases hu : u = t
        · subst u
          change φ (pderiv (slot t k) (term g t)) = 0
          rw [dterm, ← partials, ht]
        · rw [show pderiv (.inl (u, k)) (term g t) = 0 from dterm_other g hu k, map_zero]
      · exact Fin.elim0 e
    rw [sliceMinor, RingHom.map_det]
    exact Matrix.det_eq_zero_of_row_eq_zero 1 (fun j => hz (v j))
  · intro h
    apply (minors_iff hst φ).mpr
    intro a b
    have hp (j : Fin 3) (hj : j ≠ i) :
        φ (pderiv (slot s j) (equation g)) * φ (pderiv (slot t b) (equation g)) = 0 := by
      rw [← map_mul, ← sliceMinor_pair hst i j b hj, h]
    by_cases ha : a = i
    · subst a
      have he := radial_term hg φ s
      rw [hf, mul_zero] at he
      have hz := congrArg (fun x => x * φ (pderiv (slot t b) (equation g))) he
      simp only [radial, Finset.sum_mul, zero_mul, mul_assoc] at hz
      rw [Finset.sum_eq_single i] at hz
      · change φ (X (slot s i)) * (_ * _) = 0 at hz
        rwa [hx, one_mul] at hz
      · intro j _ hj
        exact mul_eq_zero_of_right _ (hp j hj)
      · simp
    · exact hp a ha

include hst in
/-- Equality on every affine chart with the ideal given by the
Jacobian criterion for a three-equation complete intersection. -/
theorem affine_jacobian :
    (singular hg).ideal (chart (slot s i)) =
      (D hg).ideal (chart (slot s i)) ⊔
      Ideal.span (Set.range fun v => normalize (slot s i) (sliceMinor g s t i v)) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [singular, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, sup_le_iff, sup_le_iff,
    D, chart_cut, chart_cut, Ideal.span_le, Set.range_subset_iff]
  refine and_congr_right fun h => ?_
  rw [sliceMinor_iff hg hst i _ (test_coord _ _) (h s)]
  simp only [test, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rfl

end NcCubic.Paper.Split.Singular
