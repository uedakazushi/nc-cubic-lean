/- On the normalized affine charts X_a = 1, the scheme structure,
smoothness and reducedness all agree with the polynomial quotients. -/
module

public import NcCubic.PaperVanishingVariety
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open ResidualZero (slice chartEquiv structureMap coeffAway chartEquiv_coeff)
open Stacks.HomogeneousIdeal (quotientGrading mk_mem_quotientGrading)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n : ℕ} (Z : Variety r n) (a : Idx r)

abbrev A := S r ⧸ slice Z.ideal a
abbrev away := Away (quotientGrading Z.ideal) (Join.coordinate Z.ideal a)
abbrev chartMap : Spec (.of (Z.away a)) ⟶ Z.scheme :=
  Proj.awayι (quotientGrading Z.ideal) _ (Join.degree Z.ideal a) Nat.one_pos

theorem chart_smooth : Algebra.Smooth ℂ (Z.A a) := by
  have := Z.smooth
  have h : Smooth (Z.chartMap a ≫ Z.proj) := by infer_instance
  rw [chartMap,proj,structureMap,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,
    ← CommRingCat.ofHom_comp] at h
  have hc : RingHom.Smooth (coeffAway Z.ideal a) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  rw [← RingHom.smooth_algebraMap]
  change RingHom.Smooth (algebraMap ℂ (S r ⧸ slice Z.ideal a))
  rw [← chartEquiv_coeff]
  exact hc.comp (RingHom.Smooth.of_bijective (chartEquiv Z.ideal a).bijective)

theorem chart_reduced : _root_.IsReduced (Z.A a) := by
  have := Z.smooth
  have : IsNormal (Spec (CommRingCat.of ℂ)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed ℂ)
  have := isNormal_of_smooth Z.proj
  have ha := affine_isReduced_iff _ |>.mp (isReduced_of_isOpenImmersion (Z.chartMap a))
  exact isReduced_of_injective (chartEquiv Z.ideal a).symm.toRingHom
    (chartEquiv Z.ideal a).symm.injective

theorem clear {f : S r} {d : ℕ} (hf : f.IsHomogeneous d) (h : f ∈ slice Z.ideal a) :
    ∃ k : ℕ, X a ^ k * f ∈ Z.ideal.toIdeal := by
  have he : DegreeOneChart.dehom _ (Join.degree Z.ideal a)
      (Ideal.Quotient.mk Z.ideal.toIdeal f) = 0 := by
    apply (chartEquiv Z.ideal a).injective
    rw [map_zero]
    exact (DegreeOneChart.quotientEquiv_dehom Z.ideal.toIdeal (quotientGrading Z.ideal)
      (Join.degree Z.ideal a) f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [DegreeOneChart.dehom_of_mem _ _ (n := d) (mk_mem_quotientGrading Z.ideal hf)] at he
  have hh := congrArg HomogeneousLocalization.val he
  rw [Away.val_mk,val_zero,Localization.mk_eq_mk',IsLocalization.mk'_eq_zero_iff] at hh
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := hh
  refine ⟨k,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul,map_pow]
  exact hk

end NcCubic.Paper.LowTwist.Variety
