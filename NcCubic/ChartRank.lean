/- Rank of the pairing on all regular functions on a chart, including on X. -/
module
public import NcCubic.ConeRank
public import NcCubic.PointEvaluation
public import NcCubic.Geometry.AmbientChartAlgebra

@[expose] public noncomputable section
namespace NcCubic.ChartEvaluation
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BracketRank BlockRank
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
variable {n : ℕ} {Z : Scheme} {i : Fin (n+1)} {z : CoordinateSpace (n+1)}

theorem sectionsChartEquiv_variable (i : Fin (n+1)) (j : Fin n) :
    Stacks.ProjectiveChart.sectionsChartEquiv ℂ i (X j) = ratio i (i.succAbove j) := by
  change sections i (Stacks.ProjectiveChart.chartRingEquiv ℂ i (X j)) = _
  apply congrArg (sections i)
  apply HomogeneousLocalization.val_injective
  rw [projectiveChartEquiv_X_val, projectiveRatio_val]

def ambientPairing (B : StructureSheafBracket (ProjectiveAmbient n)) (hi : z i ≠ 0)
    (a b : Γ(ProjectiveAmbient n,chart i)) := evalSection hi (B.bracket (chart i) a b)

theorem ambient_rank_of_ratios (B : StructureSheafPoisson (ProjectiveAmbient n))
    (hB : B.IsRelative (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ n))
    (hi : z i ≠ 0) :
    HasRank (ambientPairing B.toStructureSheafBracket hi)
      (matrix (ambientPairing B.toStructureSheafBracket hi) (ratio i) (ratio i)).rank := by
  let e := Stacks.ProjectiveChart.sectionsChartEquiv ℂ i
  apply hasRank_of_generators _ (x := ratio i) _ _ rfl
  · intro a b
    change evalSection hi (B.bracket _ a b) = -evalSection hi (B.bracket _ b a)
    rw [B.skew, map_neg]
  · apply span_of_polynomial _ _ e.toRingHom e.surjective i.succAbove
      (sectionsChartEquiv_variable i) (evalSection hi)
    · intro a c
      change evalSection hi (B.bracket _ a (Stacks.ProjectiveChart.sectionsChartEquiv ℂ i (C c))) = 0
      rw [ambientSectionsChartEquiv_C, hB, map_zero]
    · intro a b c
      simp only [ambientPairing, B.add_right, map_add]
    · intro a b c
      simp only [ambientPairing, B.leibniz, map_add, map_mul]

variable (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (hJac : SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F P)))

include hJac in
theorem ambient_rank (hi : z i ≠ 0) :
    HasRank (ambientPairing (contractionProjectiveBracket F P hF) hi)
      (ratioMatrix F P z i).rank := by
  have h : matrix (ambientPairing (contractionProjectiveBracket F P hF) hi)
      (ratio i) (ratio i) = ratioMatrix F P z i :=
    Matrix.ext fun l j => eval_ambient_ratio hi _ (contractionCoefficients_isHomogeneous F P hF)
      (contraction_skew F P) j l
  rw [← h]
  exact ambient_rank_of_ratios _ (contractionProjectivePoisson_relative F P hF hJac) hi

variable (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})

def hypersurfacePairing (B : StructureSheafBracket Z) (hi : z i ≠ 0) (hz : eval z F = 0)
    (a b : Γ(Z,Stacks.ProjectiveChart.subschemeChart ι i)) :=
  evalOnX ι F hF hideal hi hz (B.bracket _ a b)

include hJac in
theorem hypersurface_rank (hi : z i ≠ 0) (hz : eval z F = 0)
    (B : StructureSheafBracket Z)
    (hB : ∀ U a b, B.bracket U a b = (hypersurfaceGlobalBracket ι F P hF hideal).bracket U a b) :
    HasRank (hypersurfacePairing F hF ι hideal B hi hz) (ratioMatrix F P z i).rank := by
  refine (ambient_rank F P hF hJac hi).descend (ι.app (chart i)).hom
    (ι.app_surjective _ (Stacks.ProjectiveChart.isAffineOpen_basicOpen_X i)) _ ?_
  intro a b
  unfold hypersurfacePairing ambientPairing
  rw [hB, eval_hypersurface_pullback]

end NcCubic.ChartEvaluation
