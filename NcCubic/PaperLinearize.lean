/- A-v66, Lemma pg-linearize. -/
module

public import NcCubic.CubicJacobi
public import NcCubic.ExteriorComparison
public import NcCubic.Geometry.CanonicalHypersurface

@[expose] public section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory
open CubicDifferential HessianCompatibility Geometry.CanonicalHypersurface

/-- The two conclusions in coordinates, for an arbitrary number of variables.
Freeness is a property of the Hessian system itself, independent of Jacobi. -/
theorem linearize_of_isolated {N : ℕ} (F : CubicPolynomial N) (P : Trivector N)
    (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F) :
    (SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F P)) ↔
      ∀ p, hessianForm F p ∈ compatibleForms P) ∧
    (∀ w : CoordinateSpace N, w ≠ 0 → ∃ H ∈ (hessianLinearMap F hF).range, H w w ≠ 0) := by
  refine ⟨?_, hessian_range_basepoint_free hF hgrad⟩
  rw [CubicJacobi.jacobi_iff_hessians_compatible F P hF hgrad]
  exact ⟨fun h p => hessianForm_mem_compatibleForms F P p (h p), fun h p => (h p).1⟩

/-- The cone Jacobi identity for an exterior tensor is equivalent to membership
of every Hessian in K(P). The system of Hessians has no projective base point. -/
def LinearizeStatement : Prop :=
  ∀ (n : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : ⋀[ℂ]^3 (CoordinateSpace (n+2))),
    (SatisfiesJacobi (bracketFromCoefficients
      (contractionCoefficients F (exteriorTrivectorEquiv (n+2) P))) ↔
      ∀ p, hessianForm F p ∈ compatibleForms (exteriorTrivectorEquiv (n+2) P)) ∧
    (∀ w : CoordinateSpace (n+2), w ≠ 0 →
      ∃ H ∈ (hessianLinearMap F hF).range, H w w ≠ 0)

theorem linearize : LinearizeStatement := by
  intro n F hF hne hs P
  exact linearize_of_isolated F (exteriorTrivectorEquiv (n+2) P) hF
    ((smooth_iff_isolated_gradient F hF hne).mp hs)

end NcCubic.Paper
