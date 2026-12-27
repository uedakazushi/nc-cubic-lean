/- Converse to the comparison for a given Poisson structure.
Begin with a block decomposition of the cubic; the actual section is
the canonical one obtained from the sum of the block volume tensors. -/
module
public import NcCubic.PaperSupportOriginal
public import NcCubic.Geometry.BivectorFaithfulnessCanonical
public import NcCubic.Geometry.HypersurfaceBivector

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BlockRank JacobianBlocks
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Geometry.CotangentCoordinates Fibres.Weighted.Coordinates
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 400000

variable {n k m : ℕ} {F : CubicPolynomial (n+2)}
    (hn : 3 ≤ n) {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient (n+1))
    [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})

theorem canonical_unique (P : Trivector (n+2))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))) :
    HasStandardRepresentative ι F hF hi π P ↔ π = hypersurfaceBivector ι F P hF hi := by
  have he := hypersurfaceBivector_standardRepresentative ι F P hF hi
  refine ⟨fun hp => ?_,fun e => e.symm ▸ he⟩
  exact algebraicBivectorBracket_ext_smooth _ _ _
    (fun U a b => (hp U a b).trans (he U a b).symm)

include hn hne in
theorem canonical_normal (D : BlockData F) :
    let π := hypersurfaceBivector ι F D.tensor hF hi
    π ≠ 0 ∧ BivectorSatisfiesJacobi _ π ∧ NormalDisplay ι F hF hi π D := by
  obtain ⟨π,hπ,hj,hD⟩ := (normal (n+1) (by omega) Z ι F hne hF hi).2 D
  have e := (canonical_unique ι hF hi D.tensor π).mp hD.2.1
  subst π
  exact ⟨hπ,hj,hD⟩

include hn hne in
/-- In the specified basis, the image formulas use the supplied block
polynomials at every rank. No smoothness of the ternary restrictions is
needed for the equality of ideal sheaves. -/
theorem ideal_from_blocks (P : Trivector (n+2))
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
    (f : Potentials k m) (hf : ∀ s, (f s).IsHomogeneous 3) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ t, part f t) :
    let h := BlockHessian.homogeneous_in_basis hF b
    let π := hypersurfaceBivector ι F P hF hi
    π ≠ 0 ∧ BivectorSatisfiesJacobi _ π ∧
    DegeneracyConclusion _ h f ∧
    Bondal.OriginalBounds (k := k) (m := m) (ι ≫ (ambientIso b).inv) π f n ∧
    ∃! τ : AlgebraicBivector (ambientProjection (n+1)), Extends ι τ π ∧
      Bondal.Comparison (F := F) ι b τ π h := by
  have hk : 1 ≤ k := by
    by_contra! h
    have hk : k = 0 := by omega
    subst k
    apply hne
    apply (polynomialBasisEquiv b).injective
    rw [map_zero]
    exact hsum.trans (Finset.sum_of_isEmpty _)
  let D : BlockData F := ⟨k,m,hk,block_basis_dimension b,b,f,hf,hsum⟩
  have e : P = D.tensor :=
    (LinearEquiv.symm_apply_eq _).mp ((hasBlockTrivector_iff_exterior P b).mp hP)
  subst P
  obtain ⟨hπ,hj,hD⟩ := canonical_normal hn ι hne hF hi D
  have hs := (PlaneGradient.isolated_in_basis_iff F b).mpr
    (ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hi)
  have h := BlockHessian.homogeneous_in_basis hF b
  have hb := Bondal.bounds h hs hn D.size_eq hf hsum
  exact ⟨hπ,hj,degeneracyConclusion h hs hf hsum,Bondal.intrinsic ι hF hi _ D hD h hb⟩

include hn hne in
/-- The same section gives the two support and coproduct descriptions
when the plane restrictions are smooth. -/
theorem support_from_blocks (D : BlockData F) (hp : CriticalCover.SmoothPlanes D.f) :
    let π := hypersurfaceBivector ι F D.tensor hF hi
    ∃! τ : AlgebraicBivector (ambientProjection (n+1)), Extends ι τ π ∧
      (∀ τ', Extends ι τ' π → τ' = τ) ∧ BivectorSatisfiesJacobi _ τ ∧
      DegeneracySupport.OriginalData ι π D τ hp :=
  DegeneracySupport.original ι _ D hp hne hF hi (canonical_normal hn ι hne hF hi D).2.2

end NcCubic.Paper
