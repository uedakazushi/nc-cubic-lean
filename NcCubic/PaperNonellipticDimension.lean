/- Actual Krull dimension of the canonical smooth projective cubic,
computed from every standard affine open. -/
module

public import NcCubic.Geometry.CanonicalHypersurface
public import NcCubic.GradientIndependence
public import StacksFrontier.Topology.Dimension.OpenCover
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry Geometry.ChartComparison
open Stacks.ProjectiveChart
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dehom_ne {n d : ℕ} {F : CubicPolynomial (n+1)}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) (j : Fin (n+1)) :
    dehomCoeff ℂ j F ≠ 0 := by
  rw [dehomCoeff_eq_dehomogenize]
  apply AffineChart.dehomogenize_ne_zero hF.rename_isHomogeneous
  exact (map_ne_zero_iff _ (rename_injective _ (pivotReindex j).injective)).mpr hne

/-- No chart is empty: a unit equation would give a zero homogeneous partial. -/
theorem dehom_nonunit {n : ℕ} {F : CubicPolynomial (n+2)} (hF : F.IsHomogeneous 3)
    (hiso : HasIsolatedGradientZero F) (j : Fin (n+2)) :
    ¬ IsUnit (dehomCoeff ℂ j F) := by
  intro hu
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have h := (GradientIndependence.gradient_linearlyIndependent hF hiso).ne_zero (j.succAbove 0)
  have hn := dehom_ne (CubicDifferential.derivative_homogeneous hF (j.succAbove 0)) h j
  rw [← pderiv_dehomCoeff, hc, pderiv_C] at hn
  exact hn rfl

section Charts
variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n+2)) ℂ))
  [IsClosedImmersion ι]
  {F : CubicPolynomial (n+2)} (hF : F.IsHomogeneous 3) (hne : F ≠ 0)
  (hiso : HasIsolatedGradientZero F)
  (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
    (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
include hF hne hiso hi in
theorem chart_dimension (j : Fin (n+2)) :
    topologicalKrullDim (subschemeChart ι j) = n := by
  let U := subschemeChart ι j
  have hU := isAffineOpen_subschemeChart ι j
  have he : topologicalKrullDim U = ringKrullDim Γ(Z,U) :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hU.isoSpec).isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have hm : F ∈ homogeneousSubmodule (Fin (n+2)) ℂ (3 • (1:ℕ)) := hF
  exact he.trans ((chartQuotientEquiv ι j F hm hi).ringKrullDim.symm.trans
    (Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton ℂ (Fin (n+1))
      (by simp) _ (dehom_ne hF hne j) (dehom_nonunit hF hiso j)))

include hF hne hiso hi in
theorem projective_dimension : topologicalKrullDim Z = n := by
  apply le_antisymm
  · apply topologicalKrullDim_le_of_isOpen_cover
      (fun j => (subschemeChart ι j : Set Z)) (fun j => (subschemeChart ι j).isOpen)
    · intro x
      apply TopologicalSpace.Opens.mem_iSup.mp
      rw [iSup_subschemeChart_eq_top]
      exact TopologicalSpace.Opens.mem_top x
    · exact fun j => (chart_dimension ι hF hne hiso hi j).le
  · exact (chart_dimension ι hF hne hiso hi 0).ge.trans
      (topologicalKrullDim_subspace_le Z (subschemeChart ι 0))

end Charts
end NcCubic.Paper.Nonelliptic
