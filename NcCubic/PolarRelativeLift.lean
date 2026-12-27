/- Local normalized lifts of a point in the quotient group glue over
the original test algebra. Invertibility can be checked after mapping to
residue fields, and equality after mapping to local rings. -/
module
public import NcCubic.PolarRelativeContract

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open Family RelativeGroup ProjectiveAut
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem unit_of_local (a : A)
    (h : ∀ (D : Type) [CommRing D] [Algebra ℂ D] [IsLocalRing D] (f : A →ₐ[ℂ] D),
      IsUnit (f a)) : IsUnit a := by
  by_contra hn
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field I
  exact (h (A ⧸ I) (Ideal.Quotient.mkₐ ℂ I)).ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl)))

variable (L : Functional N) (x : Point N A)
  (h : ∀ (D : Type) [CommRing D] [Algebra ℂ D] [IsLocalRing D] (f : A →ₐ[ℂ] D),
    ∃ g : Change N D, Point.change g = Point.base f x ∧ measure L g.1.val = 1)

include h in
theorem inverseMatrix_unit : IsUnit (inverseMatrix L x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply unit_of_local
  intro D _ _ _ f
  obtain ⟨g,hg,hn⟩ := h D f
  change IsUnit (f.toRingHom _)
  rw [RingHom.map_det,RingHom.mapMatrix_apply,inverseMatrix_base,← hg,recover_matrix L g hn]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (g.1⁻¹).isUnit

include h in
theorem inverseWeight_unit : IsUnit (inverseWeight L x) := by
  apply unit_of_local
  intro D _ _ _ f
  obtain ⟨g,hg,hn⟩ := h D f
  rw [inverseWeight_base,← hg,recover_weight L g hn]
  exact (g.2⁻¹).isUnit

include h in
theorem lift_of_local :
    ∃ g : Change N A, Point.change g = x := by
  obtain ⟨M,hM⟩ := inverseMatrix_unit L x h
  obtain ⟨a,ha⟩ := inverseWeight_unit L x h
  let k : Change N A := (M,a)
  refine ⟨k⁻¹,Point.ext ?_⟩
  intro D _ _ _ f
  obtain ⟨g,hg,hn⟩ := h D f
  have he : Change.base f.toRingHom k = g⁻¹ := by
    apply Prod.ext
    · apply Units.ext
      change M.val.map f.toRingHom = (g.1⁻¹).val
      rw [hM,inverseMatrix_base,← hg,recover_matrix L g hn]
    · apply Units.ext
      change f a.val = (g.2⁻¹).val
      rw [ha,inverseWeight_base,← hg,recover_weight L g hn]
  rw [Point.base_change,map_inv,he,inv_inv,hg]

end NcCubic.Paper.RelativeFibre
