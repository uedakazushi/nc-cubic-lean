/- A-v66, Corollary pg-cubic-fourfold-elliptic. -/
module

public import NcCubic.PaperHessianBasis
public import NcCubic.PaperHessianConverse
public import NcCubic.PaperElliptic

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HessianPlane
variable {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)]
    (F : CubicPolynomial 6) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {F})

def RankFour : Prop :=
  ∃ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5),
    BivectorSatisfiesJacobi _ π ∧ Generic.Rank ι F hF hi π 4

/-- The same presentation of this particular section gives both
the two Jacobian bivectors and the purely elliptic divisor. -/
def EveryStructure : Prop :=
  ∀ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5),
    BivectorSatisfiesJacobi _ π → Generic.Rank ι F hF hi π 4 →
      ∃ (b : Split.Basis) (g : Split.Forms) (hg : ResidualZero.FixedSmooth g)
        (e : polynomialInBasis F b = Split.equation g),
          NormalDisplay ι F hF hi π (Split.datum hg b e) ∧ Split.PurelyElliptic hg

omit [Smooth (ι ≫ projToSpecCoeff ℂ 5)] in
theorem rank_nonzero (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5))
    (hr : Generic.Rank ι F hF hi π 4) : π ≠ 0 := by
  rintro rfl
  obtain ⟨_,_,_,⟨x,hx,hd⟩,hh,_⟩ := hr
  obtain ⟨hz,h⟩ := hh x hx hd
  obtain ⟨i,hx'⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hz
  obtain ⟨p,a,ha⟩ := (h i hx' hx).2
  have he : BracketRank.matrix (ChartEvaluation.hypersurfacePairing F hF ι hi
      (algebraicBivectorBracket (ι ≫ projToSpecCoeff ℂ 5) 0) hx' hx) a a = 0 := by
    ext
    simp [BracketRank.matrix,ChartEvaluation.hypersurfacePairing]
  simp [he] at ha

include hne

theorem every : EveryStructure ι F hF hi := by
  intro π hj hr
  obtain ⟨D,hd⟩ := (normal 5 (by decide) Z ι F hne hF hi).1 π (rank_nonzero ι F hF hi π hr) hj
  have hk := Generic.unique ι F hF hi π hr (Generic.of_display ι F hF hi hd)
  obtain ⟨b,g,hg,e,rfl⟩ := identify
    (ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hi) D (by omega)
  exact ⟨b,g,hg,e,hd,Split.purelyElliptic hg⟩

theorem rank_iff : RankFour ι F hF hi ↔ Separated F := by
  constructor
  · rintro ⟨π,hj,hr⟩
    obtain ⟨b,g,hg,e,_⟩ := every ι F hne hF hi π hj hr
    exact ⟨b,g,hg,e⟩
  · rintro ⟨b,g,hg,e⟩
    obtain ⟨π,_,hj,_,hr⟩ := Split.poisson hg b e ι hne hF hi
    exact ⟨π,hj,hr⟩

end HessianPlane

open HessianPlane (RankFour Separated ContainsPlane EveryStructure)

/-- The rank locus in condition (3) is in ambient projective space.
The converse from a plane uses the proven pencil splitting argument. -/
def HessianStatement : Prop :=
  ∀ {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)]
    (F : CubicPolynomial 6), F ≠ 0 → ∀ (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {F}),
    (RankFour ι F hF hi ↔ Separated F) ∧ (Separated F ↔ ContainsPlane F) ∧
    EveryStructure ι F hF hi

theorem hessian : HessianStatement := by
  intro Z ι _ _ F hn hF he
  have hi := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hn he
  exact ⟨HessianPlane.rank_iff ι F hn hF he,⟨HessianPlane.contains hF hi,
    HessianPlane.separate hF hi⟩,HessianPlane.every ι F hn hF he⟩

end NcCubic.Paper
