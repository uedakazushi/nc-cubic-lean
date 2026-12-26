/- General rank 2k for the cone and the induced operations on both schemes. -/
module
public import NcCubic.ChartRank
public import NcCubic.Geometry.ChartComparison

@[expose] public noncomputable section
namespace NcCubic.ChartEvaluation
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BracketRank BlockRank CubicLocus
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {Z : Scheme}
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})

/-- All ranks are tested on arbitrary functions. Both the witness open
and its density are in the original coordinates. The rank test on each
scheme is simultaneous on all standard charts containing the point. -/
def GenericRanks (A : StructureSheafBracket (ProjectiveAmbient n)) (B : StructureSheafBracket Z)
    (r : ℕ) : Prop :=
  Generically 0 (fun z : CoordinateSpace (n+1) =>
    HasRank (conePairing F P z) r ∧
    ∀ (i : Fin (n+1)) (hi : z i ≠ 0), HasRank (ambientPairing A hi) r) ∧
  Generically F (fun z =>
    HasRank (conePairing F P z) r ∧
    ∀ (i : Fin (n+1)) (hi : z i ≠ 0),
      HasRank (ambientPairing A hi) r ∧
      ∀ hz : eval z F = 0, HasRank (hypersurfacePairing F hF ι hideal B hi hz) r)

/-- A rank theorem for any standard representative, in any displayed
block normal form. Neither an ambient lift nor any rank hypothesis is required. -/
theorem genericRanks [Smooth (ι ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (hne : F ≠ 0) (B : StructureSheafBracket Z)
    (hB : ∀ U a b, B.bracket U a b = (hypersurfaceGlobalBracket ι F P hF hideal).bracket U a b)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : n+1 = 3*k+m)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+1))) (f : Potentials k m)
    (hf : ∀ s, (f s).IsHomogeneous 3) (hp : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) :
    GenericRanks ι F P hF hideal (contractionProjectiveBracket F P hF) B (2*k) := by
  have hiso := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hideal
  have hJac := normalForm_satisfiesJacobi F P ⟨k,m,hk,hkm,b,f,hf,hp,hsum⟩
  obtain ⟨ha,hx⟩ := generic_ranks hN hF hiso hkm hf hp hsum
  constructor
  · apply ha.mono
    intro z _ _ hr
    refine ⟨hr.1 ▸ cone_rank F P z,fun i hi => ?_⟩
    exact hr.2 i hi ▸ ambient_rank F P hF hJac hi
  · apply hx.mono
    intro z _ _ hr
    refine ⟨hr.1 ▸ cone_rank F P z,fun i hi => ?_⟩
    rw [← hr.2 i hi]
    exact ⟨ambient_rank F P hF hJac hi, fun hz =>
      hypersurface_rank F P hF hJac ι hideal hi hz B hB⟩

end NcCubic.ChartEvaluation
