/- The plane curve is smooth of genus one. We use the degree-three
hypersurface sequence as in StacksFrontier/AlgebraicGeometry/Curves/
PlaneCurveGenus (Apache-2.0, Tag 0BYD). The complementary scheme is
identified with the three Artin rings already computed. -/
module
public import NcCubic.PaperThreefoldCurve
public import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open MvPolynomial AlgebraicGeometry CategoryTheory DegeneracySupport
open Geometry.CanonicalHypersurface
open AlgebraicGeometry.ProjectiveSpectrum.Proj
  (projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev planeMap : E₀ ⟶ Spec (CommRingCat.of ℂ) :=
  embedding plane plane_degree ≫ projToSpecCoeff ℂ 2

theorem genus_one : genus planeMap = 1 := by
  have he := idealOfClosedSubscheme_embedding plane plane_degree 0 1 Fin.zero_ne_one
  have key := finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg ℂ 2 1 3
    (embedding plane plane_degree) ⟨plane,plane_degree⟩ plane_ne
    (projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span ℂ 3
      (embedding plane plane_degree) ⟨plane,plane_degree⟩ he)
    (isZero_twistCohomology_plane_one ℂ 0) (isZero_twistCohomology ℂ 2 0 2 (by norm_num))
  rw [genus_eq_finrank_structureSheafCohomology,planeMap,key,finrank_twistCohomology_plane_top]

theorem curve_dimension : IsIntegral E₀ ∧ topologicalKrullDim E₀ = 1 := by
  have hp := CubicLocus.prime_cubic (by simp) plane_degree plane_isolated
  have : planeIdeal.toIdeal.IsPrime := (Ideal.span_singleton_prime plane_ne).mpr hp
  have hh : planeIdeal.toIdeal.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero plane_ne) hp.not_isUnit
  have hl : planeIdeal.toIdeal.height < Nat.card (Fin 3) := by
    rw [hh,Nat.card_fin]
    decide
  have hd : ringKrullDim (CubicPolynomial 3 ⧸ planeIdeal.toIdeal) = ↑(1+1 : ℕ) := by
    apply Join.eq_nat_of_add_eq (m := 1)
    have he := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim
      ℂ (CubicPolynomial 3) planeIdeal.toIdeal (show planeIdeal.toIdeal.height = ↑(1:ℕ) by simp [hh])
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial,Nat.card_fin] at he
    exact he
  have hv (i : Fin 3) : X i - 1 ∉ planeIdeal.toIdeal := by
    have hz : planeIdeal.toIdeal ≤ RingHom.ker (eval (0 : Fin 3 → ℂ)) := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      simp [RingHom.mem_ker,plane]
    intro h
    have he := RingHom.mem_ker.mp (hz h)
    simp at he
  exact ⟨Join.integral planeIdeal hl,Join.proj_dimension planeIdeal hd hv hl⟩

theorem base_point : (![1,-1,0] : Fin 3 → ℂ) ≠ 0 ∧ eval ![1,-1,0] plane = 0 := by
  refine ⟨fun h => one_ne_zero (congrFun h 0),?_⟩
  norm_num [plane,Fin.sum_univ_succ]

abbrev residualSheaf := residual planes
abbrev zeroSheaf := hypersurface planes ⊔ degeneration planes 0

theorem z_eq : ResidualZero.zIdeal planes = Z := by
  apply HomogeneousIdeal.ext
  rw [ResidualZero.zIdeal_eq]
  change Ideal.span (Set.range (CriticalCover.allGrad potentials)) ⊔
    Ideal.span {PlaneGradient.total potentials} =
    Ideal.span (Set.range fun i => pderiv (.inl i) (FermatThickening.fermat 1 2)) ⊔
      Ideal.span {FermatThickening.fermat 1 2}
  unfold CriticalCover.allGrad
  rw [sum_block]

theorem residual_component : ∃ e : FermatThickening.scheme Z ≅ residualSheaf.subscheme,
    e.hom ≫ residualSheaf.subschemeι = FermatThickening.inclusion Z := by
  apply Split.closed_iso
  have he := ResidualZero.z_sheaf planes
  rw [z_eq] at he
  exact he

theorem residual_lengths : ResidualData residualSheaf.subscheme := by
  obtain ⟨e,_⟩ := residual_component
  exact residual_data (decompose ≪≫ e)

theorem zero_eq : zeroSheaf = E ⊓ residualSheaf := by
  rw [zeroSheaf,restricted_zero,curves,iInf_unique,inf_comm]
  rfl

end NcCubic.Paper.Threefold
