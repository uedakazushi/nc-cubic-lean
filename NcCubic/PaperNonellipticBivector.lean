/- The actual bivector interpretation of the fixed zero scheme. -/
module

public import NcCubic.PaperNonellipticBivectorComparison
public import NcCubic.PaperNonellipticDifferential
public import NcCubic.PaperNonellipticComponent
public import NcCubic.PaperNonellipticGeometry

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial Geometry AlgebraicGeometry CategoryTheory JacobiRestriction
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

theorem property_of_standard {n : ℕ} {Z : Scheme}
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι] (G : CubicPolynomial (n+1))
    (hG : G.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})
    (P : Trivector (n+1))
    (π : bivectorCoefficientSections (ι ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ n))
    (hP : HasStandardRepresentative ι G hG hideal π P)
    (A : StructureSheafBracket Z → Prop)
    (hA : ∀ B : StructureSheafBracket Z, (∀ U a b, B.bracket U a b =
      (hypersurfaceGlobalBracket ι G P hG hideal).bracket U a b) → A B) :
    A (algebraicBivectorBracket (ι ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ n) π) :=
  hA _ hP

variable (ε : Kind)

/-- Every bivector section, with the coefficient action from the structure morphism. -/
def realize : Trivector 7 ≃ₗ[ℂ] bivectorCoefficientSections (structureMap ε) :=
  hypersurfaceBivectorEquiv (inclusion ε) (by decide) (cubic ε) (cubic_ne ε)
    (cubic_homogeneous ε) (cubicIdeal ε)

theorem realize_standard (P : Trivector 7) :
    HasStandardRepresentative (inclusion ε) (cubic ε) (cubic_homogeneous ε)
      (cubicIdeal ε) (realize ε P) P :=
  hypersurfaceBivector_standardRepresentative (inclusion ε) (cubic ε) P
    (cubic_homogeneous ε) (cubicIdeal ε)

/-- The fixed algebra uses all scalar equations of the actual Schouten
self-bracket on all opens. It records its full nonreduced structure. -/
theorem fixed_ideal : bivectorIdeal (structureMap ε) (realize ε) = poissonIdeal ε :=
  bivectorIdeal_eq (inclusion ε) (cubic ε) (cubic_homogeneous ε) (cubicIdeal ε)
    (by decide) (cubic_ne ε) (isolated ε) (realize ε) (realize_standard ε)

theorem mixed_geometric (P Q : Trivector 7) :
    compatible (structureMap ε) (realize ε P) (realize ε Q) ↔
      Schouten.coefficients (contractionCoefficients (cubic ε) P)
        (contractionCoefficients (cubic ε) Q) = 0 :=
  compatible_iff (inclusion ε) (cubic ε) (cubic_homogeneous ε) (cubicIdeal ε) (by decide)
    (cubic_ne ε) (isolated ε) P Q (realize ε P) (realize ε Q)
    (realize_standard ε P) (realize_standard ε Q)

theorem mixed_tangent (Q : Trivector 7) :
    compatible (structureMap ε) (realize ε P₀) (realize ε Q) ↔ Q ∈ L :=
  (mixed_geometric ε P₀ Q).trans (mixed_L_iff ε Q)

theorem jacobi_geometric (P : Trivector 7) :
    BivectorSatisfiesJacobi (structureMap ε) (realize ε P) ↔
      SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients (cubic ε) P)) :=
  (compatible_self (structureMap ε) (realize ε P)).symm.trans
    ((mixed_geometric ε P P).trans (Schouten.self_eq_zero_iff _ (contraction_skew (cubic ε) P)))

theorem plane_poisson (w : Fin 2 → ℂ) :
    BivectorSatisfiesJacobi (structureMap ε) (realize ε (member w)) :=
  (jacobi_geometric ε _).mpr (plane_jacobi ε w)

theorem member_ranks (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) :
    RankFour ε w (algebraicBivectorBracket (structureMap ε) (realize ε (member w))) :=
  property_of_standard (inclusion ε) (cubic ε) (cubic_homogeneous ε) (cubicIdeal ε)
    (member w) (realize ε (member w)) (realize_standard ε (member w))
    (RankFour ε w) (member_ranks_standard ε w hw)

end NcCubic.Paper.Nonelliptic
