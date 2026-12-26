/- The canonical projective hypersurfaces and the actual rank of the
induced operations on all standard charts of a dense open. -/
module

public import NcCubic.PaperNonellipticRestriction
public import NcCubic.PaperNonellipticDimension
public import NcCubic.NormalRank

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry CanonicalHypersurface
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev variety (ε : Kind) : Scheme := scheme (cubic ε) (cubic_homogeneous ε)
abbrev inclusion (ε : Kind) : variety ε ⟶ ProjectiveAmbient 6 :=
  embedding (cubic ε) (cubic_homogeneous ε)
abbrev structureMap (ε : Kind) := inclusion ε ≫ projToSpecCoeff ℂ 6

theorem cubicIdeal (ε : Kind) :
    ProjectiveSpectrum.Proj.idealOfClosedSubscheme (homogeneousSubmodule Index ℂ)
      (inclusion ε) = Ideal.span {cubic ε} :=
  idealOfClosedSubscheme_embedding _ _ 0 1 (by decide)

instance variety_smooth (ε : Kind) : Smooth (structureMap ε) :=
  (smooth_iff_isolated_gradient (n := 5) (cubic ε) (cubic_homogeneous ε) (cubic_ne ε)).mpr
    (isolated ε)

theorem variety_dimension (ε : Kind) : topologicalKrullDim (variety ε) = 5 := by
  simpa using projective_dimension (n := 5) (inclusion ε) (cubic_homogeneous ε) (cubic_ne ε)
    (isolated ε) (cubicIdeal ε)

theorem fermat_smooth : Smooth (embedding fermat fermat_homogeneous ≫ projToSpecCoeff ℂ 2) :=
  (smooth_iff_isolated_gradient (n := 1) fermat fermat_homogeneous fermat_prime.ne_zero).mpr
    fermat_isolated

theorem singular_not_smooth (ε : Kind) :
    ¬Smooth (embedding (singular ε) (singular_homogeneous ε) ≫ projToSpecCoeff ℂ 2) := by
  rw [smooth_iff_isolated_gradient (n := 1) _ _ (singular_irreducible ε).ne_zero]
  intro h
  have hz := h ![1,0,0] ((singular_gradient ε _).mpr ⟨rfl,rfl⟩)
  exact one_ne_zero (congrFun hz 0)

def RankFour (ε : Kind) (w : Fin 2 → ℂ) (B : StructureSheafBracket (variety ε)) : Prop :=
  ChartEvaluation.GenericRanks (inclusion ε) (cubic ε) (member w) (cubic_homogeneous ε)
    (cubicIdeal ε) (contractionProjectiveBracket (cubic ε) (member w) (cubic_homogeneous ε)) B 4

theorem member_ranks_standard (ε : Kind) (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0)
    (B : StructureSheafBracket (variety ε))
    (hB : ∀ U a b, B.bracket U a b = (hypersurfaceGlobalBracket (inclusion ε) (cubic ε)
      (member w) (cubic_homogeneous ε) (cubicIdeal ε)).bracket U a b) :
    RankFour ε w B :=
  ChartEvaluation.genericRanks (inclusion ε) (cubic ε) (member w) (cubic_homogeneous ε)
    (cubicIdeal ε) (by decide) (cubic_ne ε) B hB (k := 2) (m := 1) (by decide) rfl
    (scaledBasis w hw) (potential ε w) (potential_homogeneous ε w) (member_block w hw)
    (potential_sum ε w hw)

end NcCubic.Paper.Nonelliptic
