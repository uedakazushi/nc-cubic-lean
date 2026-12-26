/- Smoothness of projective closed subschemes over the coefficient field
by the affine polynomial slices xᵢ = 1. -/
module

public import NcCubic.PaperZeroCIProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Stacks.HomogeneousIdeal (quotientGrading mk_mem_quotientGrading)
open CriticalCover (locus GrIdeal)
open DegreeOneChart (dehom)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} (I : GrIdeal σ)

theorem spans :
    (HomogeneousIdeal.irrelevant (quotientGrading I)).toIdeal ≤
      Ideal.span (Set.range (Join.coordinate I)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi x hx
  obtain ⟨p,hp,rfl⟩ := (Stacks.HomogeneousIdeal.mem_quotientGrading_iff I x).mp hx
  have hm := Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hi hp
  have he := Ideal.mem_map_of_mem (Ideal.Quotient.mk I.toIdeal) hm
  rw [Ideal.map_span,← Set.range_comp] at he
  exact he

theorem compact [Finite σ] : CompactSpace (locus I) := by
  refine ⟨?_⟩
  have he : (Set.univ : Set (locus I)) = ⋃ a, (Join.chart I a : Set (locus I)) := by
    rw [← TopologicalSpace.Opens.coe_iSup, Proj.iSup_basicOpen_eq_top _ _ (spans I)]
    rfl
  rw [he]
  exact isCompact_iUnion fun i => (Proj.isAffineOpen_basicOpen _ _ (Join.degree I i) Nat.one_pos).isCompact

def coeff : ℂ →+* quotientGrading I 0 where
  toFun z := ⟨Ideal.Quotient.mk I.toIdeal (C z),
    mk_mem_quotientGrading I ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _))⟩
  map_zero' := Subtype.ext (by change Ideal.Quotient.mk I.toIdeal (C 0) = 0; simp)
  map_one' := Subtype.ext (by change Ideal.Quotient.mk I.toIdeal (C 1) = 1; simp)
  map_add' z w := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp)

def structureMap : locus I ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (quotientGrading I) ≫ Spec.map (CommRingCat.ofHom (coeff I))

def coeffAway (a : σ) : ℂ →+* Away (quotientGrading I) (Join.coordinate I a) :=
  (fromZeroRingHom (quotientGrading I) _).comp (coeff I)

theorem coeffAway_eq (a : σ) (z : ℂ) :
    coeffAway I a z = dehom (quotientGrading I) (Join.degree I a)
      (Ideal.Quotient.mk I.toIdeal (C z)) := by
  rw [DegreeOneChart.dehom_of_mem _ _ (n := 0)
    (show Ideal.Quotient.mk I.toIdeal (C z) ∈ quotientGrading I 0 from (coeff I z).2)]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, pow_zero]
  rfl

theorem chartEquiv_coeff (a : σ) :
    (chartEquiv I a).toRingHom.comp (coeffAway I a) =
      algebraMap ℂ (MvPolynomial σ ℂ ⧸ slice I a) := by
  ext z
  rw [RingHom.comp_apply, coeffAway_eq]
  exact DegreeOneChart.quotientEquiv_dehom I.toIdeal (quotientGrading I) (Join.degree I a) (C z)

theorem smooth_chart (a : σ) (h : Algebra.Smooth ℂ (MvPolynomial σ ℂ ⧸ slice I a)) :
    RingHom.Smooth (coeffAway I a) := by
  have he : coeffAway I a = (chartEquiv I a).symm.toRingHom.comp
      (algebraMap ℂ (MvPolynomial σ ℂ ⧸ slice I a)) := by
    rw [← chartEquiv_coeff]
    apply RingHom.ext
    intro z
    exact ((chartEquiv I a).symm_apply_apply _).symm
  rw [he]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr h)
    (RingHom.Smooth.of_bijective (chartEquiv I a).symm.bijective)

theorem smooth_of_slices (h : ∀ a, Algebra.Smooth ℂ (MvPolynomial σ ℂ ⧸ slice I a)) :
    Smooth (structureMap I) := by
  let _ : IsZariskiLocalAtSource (@Smooth) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan (quotientGrading I)
    (Join.coordinate I) (m := fun _ => 1) (Join.degree I) (fun _ => Nat.one_pos) (spans I)
  apply IsZariskiLocalAtSource.of_openCover 𝒰.openCover
  change ∀ a : σ, Smooth (Proj.awayι (quotientGrading I) _ (Join.degree I a) Nat.one_pos ≫ structureMap I)
  intro a
  rw [structureMap, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (smooth_chart I a (h a))

end NcCubic.Paper.ResidualZero
