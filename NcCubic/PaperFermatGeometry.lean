/- The actual smooth projective Fermat hypersurface, all of its
bivectors, and their self-bracket ideal. -/
module
public import NcCubic.PaperFermatGeneric
public import NcCubic.PaperNonellipticBivector
public import NcCubic.PaperNonellipticQuadrics

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry CanonicalHypersurface
open Stacks.AlgebraicGeometry.ProjPolyChart JacobiRestriction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev variety (n : ℕ) : Scheme := scheme (cubic (n+2)) (homogeneous (n+2))
abbrev inclusion (n : ℕ) : variety n ⟶ ProjectiveAmbient (n+1) :=
  embedding (cubic (n+2)) (homogeneous (n+2))
abbrev structureMap (n : ℕ) := inclusion n ≫ projToSpecCoeff ℂ (n+1)

theorem cubicIdeal (n : ℕ) :
    ProjectiveSpectrum.Proj.idealOfClosedSubscheme (homogeneousSubmodule (Fin (n+2)) ℂ)
      (inclusion n) = Ideal.span {cubic (n+2)} :=
  idealOfClosedSubscheme_embedding _ _ 0 1 Fin.zero_ne_one

instance variety_smooth (n : ℕ) : Smooth (structureMap n) :=
  (smooth_iff_isolated_gradient (n := n) _ _ (cubic_ne (by omega))).mpr (isolated _)

theorem variety_dimension (n : ℕ) : topologicalKrullDim (variety n) = n :=
  Nonelliptic.projective_dimension (n := n) (inclusion n) (homogeneous _)
    (cubic_ne (by omega)) (isolated _) (cubicIdeal n)

variable {n : ℕ} (hn : 3 ≤ n)

def realize : Trivector (n+2) ≃ₗ[ℂ] bivectorCoefficientSections (structureMap n) :=
  hypersurfaceBivectorEquiv (inclusion n) (by omega) (cubic (n+2)) (cubic_ne (by omega))
    (homogeneous _) (cubicIdeal n)

theorem realize_standard (P : Trivector (n+2)) :
    HasStandardRepresentative (inclusion n) (cubic (n+2)) (homogeneous _)
      (cubicIdeal n) (realize hn P) P :=
  hypersurfaceBivector_standardRepresentative (inclusion n) (cubic (n+2)) P
    (homogeneous _) (cubicIdeal n)

theorem fixed_ideal : bivectorIdeal (structureMap n) (realize hn) = poissonIdeal (n+2) :=
  bivectorIdeal_eq (inclusion n) (cubic (n+2)) (homogeneous _) (cubicIdeal n)
    (by omega) (cubic_ne (by omega)) (isolated _) (realize hn) (realize_standard hn)

theorem mixed_geometric (P Q : Trivector (n+2)) :
    compatible (structureMap n) (realize hn P) (realize hn Q) ↔
      Schouten.coefficients (contractionCoefficients (cubic _) P)
        (contractionCoefficients (cubic _) Q) = 0 :=
  compatible_iff (inclusion n) (cubic (n+2)) (homogeneous _) (cubicIdeal n) (by omega)
    (cubic_ne (by omega)) (isolated _) P Q (realize hn P) (realize hn Q)
    (realize_standard hn P) (realize_standard hn Q)

theorem jacobi_geometric (P : Trivector (n+2)) :
    BivectorSatisfiesJacobi (structureMap n) (realize hn P) ↔ Poisson P :=
  (compatible_self (structureMap n) (realize hn P)).symm.trans
    ((mixed_geometric hn P P).trans (Schouten.self_eq_zero_iff _ (contraction_skew _ P)))

theorem point_poisson (x : Fixed (n+2) →ₐ[ℂ] ℂ) :
    BivectorSatisfiesJacobi (structureMap n) (realize hn (tensor x)) := by
  apply (jacobi_geometric hn _).mpr
  apply (point_iff (ambient x)).mp
  intro p hp
  change x (Ideal.Quotient.mk _ p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]

end NcCubic.Paper.Fermat
