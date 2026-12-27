/- A-v66, Proposition pg-split-elliptic, on the original scheme.
In every adapted presentation the specified Poisson bivector has all
the asserted properties on the same cubic, for its actual powers. -/
module
public import NcCubic.PaperEllipticOriginalSection

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry
open Geometry.CanonicalHypersurface (embedding)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Split (Forms Basis OriginalSection standard definingIdeal datum)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Both the canonical closed model and every closed embedding with
the specified equation. The smoothness of the input is a conclusion.
The result applies to every section with the prescribed representative. -/
def Split.AtEveryModel {g : Forms} (hg : ResidualZero.FixedSmooth g) : Prop :=
  ∀ {F : CubicPolynomial 6}
    (b : Basis) (he : polynomialInBasis F b = Split.equation g),
    F ≠ 0 ∧ ∃ hF : F.IsHomogeneous 3,
      OriginalSection hg b he (embedding F hF) hF (definingIdeal F hF)
        (standard hg b he (embedding F hF) hF (definingIdeal F hF)) ∧
      ∀ {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
        (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
          (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {F}),
        OriginalSection hg b he ι hF hi (standard hg b he ι hF hi) ∧
        ∀ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5),
          HasStandardRepresentative ι F hF hi π (datum hg b he).tensor →
            OriginalSection hg b he ι hF hi π

theorem elliptic_original {g : Forms} (hg : ResidualZero.FixedSmooth g) :
    Split.AtEveryModel hg := by
  intro F b he
  obtain ⟨hn,hF,_⟩ := Split.smooth_basis hg b he
  refine ⟨hn,hF,Split.canonical hg b he hF,?_⟩
  intro Z ι _ hi
  exact ⟨Split.original hg b he ι hF hi,Split.of_standard hg b he ι hF hi⟩

end NcCubic.Paper
