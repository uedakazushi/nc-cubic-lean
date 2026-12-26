/- Relating the chosen frames to dehomogenized polynomial equations on each chart. -/
module
public import NcCubic.SplitLiftMap
public import NcCubic.PaperEllipticOrder

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Geometry.CanonicalHypersurface Geometry.ProjectiveCoordinateDerivatives
open ProjectiveSpectrum.Proj (projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span
  homogeneousIdealSheaf homogeneousIdealSheaf_ideal_basicOpen_eq_span_range)
open Stacks.HomogeneousIdeal Stacks.ProjQuotientChartIdeal
open Stacks.AlgebraicGeometry.HomogeneousAwayMap DegreeOneChart
open Lifting (P Xeq loc aff polynomial)
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 550000

abbrev grading := homogeneousSubmodule Ind ℂ
abbrev sections (j : Ind) := Γ(P 5,coordinateOpen j)
def normal (j : Ind) : R →+* sections j :=
  (Proj.awayToSection grading (X j)).hom.comp (dehom grading (isHomogeneous_X ℂ j))

theorem local_span (p : Lifting.Homogeneous 5 3) (j : Ind) :
    Ideal.span {loc 3 j (polynomial p)} = Ideal.span {normal j p.val} := by
  have hp : p.val.IsHomogeneous 3 := p.property
  let i := embedding p.val hp
  have hi : i.ker = Xeq (polynomial p) :=
    projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span ℂ 6 i p
      (idealOfClosedSubscheme_embedding _ hp 0 1 Fin.zero_ne_one)
  rw [← Lifting.equation,← hi]
  change (homogeneousIdealSheaf grading (equationIdeal p.val hp)).ideal (aff j) = _
  have hh : p.val ∈ grading (3 • (1 : ℕ)) := by simp
  refine (homogeneousIdealSheaf_ideal_basicOpen_eq_span_range grading (equationIdeal p.val hp)
    (isHomogeneous_X ℂ j) Nat.one_pos (fun _ : Unit => p.val) (fun _ => 3) (fun _ => hh)
    (by rw [Set.range_const]; rfl)).trans ?_
  rw [Set.range_const,normal,RingHom.comp_apply,
    dehom_of_mem grading (s := X j) (isHomogeneous_X ℂ j) (n := 3) (a := p.val) hp]
  rfl

theorem local_mem (p : Lifting.Homogeneous 5 3) (j : Ind) (J : Ideal (sections j)) :
    loc 3 j (polynomial p) ∈ J ↔ normal j p.val ∈ J := by
  rw [← Ideal.span_singleton_le_iff_mem,local_span,Ideal.span_singleton_le_iff_mem]

variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g) (s : Fin 2)

theorem to_ideal (j : Ind) {n : ℕ} (p : R) (hp : p.IsHomogeneous n)
    (hz : ellipticMap e hg s p = 0) :
    normal j p ∈ (K e hg s).ideal (aff j) := by
  rw [K,Scheme.Hom.ker_apply,normal,RingHom.comp_apply,
    dehom_of_mem grading (s := X j) (isHomogeneous_X ℂ j) (n := n) (a := p) hp]
  rw [immersion,awayToSection_mem_ker_app_projMap_iff _ _ (isHomogeneous_X ℂ j) Nat.one_pos]
  refine (awayMk_mem_ker_awayMap_iff (ellipticMap e hg s) (isHomogeneous_X ℂ j) n p
    (by simpa using hp)).mpr ⟨0,?_⟩
  rw [pow_zero,one_mul,RingHom.mem_ker]
  exact hz

end NcCubic.Paper.SplitLift
