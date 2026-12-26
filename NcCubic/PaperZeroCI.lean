/- A-v66, Proposition pg-zero-ci. -/
module

public import NcCubic.PaperZeroCIFixed
public import NcCubic.PaperZeroCIIrreducible

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CriticalCover
open BlockRank (Potentials)
open PlaneGradient (total)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

/-- Z is the residual subscheme of pg-deg-support. The irreducibility
conclusions are separate, so none requires the other loci to be smooth. -/
def Data : Prop :=
  (embedding (zIdeal h)).ker = DegeneracySupport.residual h ∧
  (m = 1 → IsEmpty (locus (zIdeal h))) ∧
  (2 ≤ m → Numerical h) ∧
  (∀ s, PositiveSmooth (blockIdeal h s)) ∧
  PositiveSmooth (deltaIdeal h) ∧ PositiveSmooth (zIdeal h)

theorem data (hi : Degeneracy.Isolated (total f)) : Data h :=
  ⟨z_sheaf h,fun hm => z_empty h hm hi,fun hm => numerical h hm hi,
    fun s => ci_irreducible (block_ci h s),ci_irreducible (delta_ci h),z_irreducible h hi⟩

end NcCubic.Paper.ResidualZero

namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank Geometry.CanonicalHypersurface
open CriticalCover (SmoothPlanes)
open PlaneGradient (total)
open ResidualZero (Ternary FixedSmooth FixedGeneral)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The assertions on a given cubic use arbitrary adapted coordinates.
The simultaneous generic assertion ranges over every choice of smooth
ternary forms and the full affine space of their homogeneous lifts. -/
def ZeroCIStatement : Prop :=
  (∀ (n k m : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials k m) (h : SmoothPlanes f),
      polynomialInBasis F b = total f → ResidualZero.Data h) ∧
  (∀ {k : ℕ} (m : ℕ) {g : Ternary k} (hg : FixedSmooth g), 0 < k → FixedGeneral m hg)

theorem zeroCI : ZeroCIStatement := by
  refine ⟨?_,fun {_} m {_} hg hk => ResidualZero.fixed_general m hg hk⟩
  intro n k m F hF hne hs b f h he
  apply ResidualZero.data h
  rw [← he]
  exact (PlaneGradient.isolated_in_basis_iff F b).mpr ((smooth_iff_isolated_gradient F hF hne).mp hs)

end NcCubic.Paper
