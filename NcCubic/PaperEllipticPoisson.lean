/- In arbitrary projective coordinates the specified two cubic forms
yield a smooth fourfold and a regular Poisson section of generic rank four. -/
module

public import NcCubic.PaperEllipticForms
public import NcCubic.GenericTwo

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry
open Geometry.CanonicalHypersurface (embedding idealOfClosedSubscheme_embedding
  smooth_iff_isolated_gradient)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Basis := Module.Basis Coord ℂ (CoordinateSpace 6)
variable {g : Forms} (hg : ResidualZero.FixedSmooth g)
    {F : CubicPolynomial 6} (b : Basis) (he : polynomialInBasis F b = equation g)

/-- The same two prescribed Jacobian brackets, with no rescaling. -/
def datum (he : polynomialInBasis F b = equation g) : BlockData F :=
  ⟨2,0,by decide,rfl,b,potentials g,(planes hg).1,he⟩

abbrev projection (F : CubicPolynomial 6) (hF : F.IsHomogeneous 3) :=
  embedding F hF ≫ projToSpecCoeff ℂ 5

theorem definingIdeal (F : CubicPolynomial 6) (hF : F.IsHomogeneous 3) :
    ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) (embedding F hF) = Ideal.span {F} :=
  idealOfClosedSubscheme_embedding F hF 0 1 Fin.zero_ne_one

include he hg in
theorem smooth_basis : F ≠ 0 ∧ ∃ hF : F.IsHomogeneous 3, Smooth (projection F hF) := by
  have hn : F ≠ 0 := by
    intro e
    apply (prime hg).ne_zero
    rw [← he,e,← polynomialBasisEquiv_apply,map_zero]
  have hd : F.IsHomogeneous 3 := by
    have he' : F = polynomialFromBasis b (equation g) :=
      (polynomialBasisEquiv b).eq_symm_apply.mpr he
    rw [he']
    exact PlaneGradient.from_basis_homogeneous _ (degree hg) b
  refine ⟨hn,hd,(smooth_iff_isolated_gradient (n := 4) F hd hn).mpr ?_⟩
  rw [← PlaneGradient.isolated_in_basis_iff F b,he]
  exact isolated hg

theorem poisson {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)] (hn : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {F}) :
    ∃ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5),
      π ≠ 0 ∧ BivectorSatisfiesJacobi _ π ∧
      NormalDisplay ι F hF hi π (datum hg b he) ∧ Generic.Rank ι F hF hi π 4 := by
  obtain ⟨π,hπ,hj,hd⟩ := (Paper.normal 5 (by decide) Z ι F hn hF hi).2 (datum hg b he)
  exact ⟨π,hπ,hj,hd,Generic.of_display ι F hF hi hd⟩

def Construction (hg : ResidualZero.FixedSmooth g) : Prop :=
  ∀ (F : CubicPolynomial 6) (b : Basis) (he : polynomialInBasis F b = equation g),
    F ≠ 0 ∧ ∃ hF : F.IsHomogeneous 3, Smooth (projection F hF) ∧
      ∃ π : AlgebraicBivector (projection F hF), π ≠ 0 ∧ BivectorSatisfiesJacobi _ π ∧
      NormalDisplay (embedding F hF) F hF (definingIdeal F hF) π (datum hg b he) ∧
      Generic.Rank (embedding F hF) F hF (definingIdeal F hF) π 4

theorem construction : Construction hg := by
  intro F b he
  obtain ⟨hn,hF,hs⟩ := smooth_basis hg b he
  exact ⟨hn,hF,hs,poisson hg b he (embedding F hF) hn hF (definingIdeal F hF)⟩

theorem adapted (g : Forms) (b : Basis) : ∃ F, polynomialInBasis F b = equation g :=
  ⟨_,(polynomialBasisEquiv b).apply_symm_apply (equation g)⟩

end NcCubic.Paper.Split
