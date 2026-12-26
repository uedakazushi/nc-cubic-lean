/- A-v66, prop:pg-casimir. Projective Poisson hypersurfaces and the
projective linear family of Poisson hyperplanes. -/
module
public import NcCubic.PaperCasimirParameters
public import NcCubic.Geometry.CanonicalHypersurface
public import NcCubic.ExteriorComparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open Geometry.CanonicalHypersurface
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Casimir

/-- The zero scheme used for testing ideal sheaf stability agrees with
the projective scheme of the homogeneous quotient. -/
theorem hypersurface_eq_ker {n d : ℕ} (G : CubicPolynomial (n+2)) (hG : G.IsHomogeneous d) :
    hypersurface G hG = (embedding G hG).ker := by
  let 𝒜 := homogeneousSubmodule (Fin (n+2)) ℂ
  let U : Fin (n+2) → (ProjectiveAmbient (n+1)).affineOpens := fun i =>
    ⟨Proj.basicOpen 𝒜 (X i), Proj.isAffineOpen_basicOpen 𝒜 _ (isHomogeneous_X ℂ i) Nat.one_pos⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top ℂ (n+1))
  intro i
  have hm : G ∈ 𝒜 (d • 1) := by rw [show d • (1 : ℕ) = d by simp]; exact hG
  have he := idealOfClosedSubscheme_embedding G hG (0 : Fin (n+2)) 1 Fin.zero_ne_one
  rw [← (hypersurface G hG).ker_subschemeι, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, chart_kernel G hG i,
    Stacks.ProjectiveChart.ker_app_basicOpen_X_eq_span_dehomCoeff ℂ i (embedding G hG) G hm he,
    Stacks.ProjectiveChart.sectionsChartEquiv_dehomCoeff ℂ i d G hm]
  rfl

/-- The rank-m linear center, its projectivization as a closed immersion in
dual block coordinates, and its exact set of hyperplanes up to scalar. -/
def LinearConclusion {n k m : ℕ}
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+1))) : Prop :=
  LinearIndependent ℂ (u b) ∧
  (∀ G : CubicPolynomial (n+1), G.IsHomogeneous 1 ∧ Central F P G ↔
    G ∈ Submodule.span ℂ (Set.range (u b))) ∧
  hyperplanes F P hF = Set.range (Projectivization.map (passive b) (passive_injective b)) ∧
  IsClosedImmersion (inclusion k m) ∧
  RingHom.ker (gradedRestriction k m) = activeIdeal k m ∧
  (∀ α : Covector (n+1), α ≠ 0 →
    (Stable F P hF (hypersurface (linear (n+1) α) (linear_degree α)) ↔
      RingHom.ker (gradedRestriction k m) ≤ RingHom.ker (eval fun i => α (b i)))) ∧
  (0 < m → parameterScheme m = ProjectiveAmbient (m-1) ∧
    Nonempty (ℙ ℂ (Fin m → ℂ) ≃ hyperplanes F P hF)) ∧
  (m = 0 → IsEmpty (parameterScheme m) ∧ hyperplanes F P hF = ∅)

theorem linear_conclusion {n k m : ℕ}
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF0 : F ≠ 0)
    (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+1))) (hP : HasBlockTrivector P b) :
    LinearConclusion F P hF b := by
  refine ⟨u_linearIndependent b, linear_center b F P hF hgrad hP,
    hyperplanes_eq_range F P hF0 hF hgrad b hP, inclusion_closed k m,
    restriction_ker k m, hyperplane_scheme_criterion F P hF0 hF hgrad b hP,
    fun hm => ⟨parameterScheme_positive m hm, ⟨hyperplanesEquiv F P hF0 hF hgrad b hP⟩⟩, ?_⟩
  rintro rfl
  exact ⟨parameterScheme_empty, hyperplanes_empty F P hF b hP hF0 hgrad⟩

end Casimir

/-- Smoothness is imposed on the actual projective cubic. The first part
needs no Jacobi or block assumption. For the remaining parts the tensor
block formula alone suffices, without any assumptions on the potential
beyond smoothness and homogeneity. -/
def CasimirStatement : Prop :=
  ∀ (n : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ T : ⋀[ℂ]^3 (CoordinateSpace (n+2)),
    let P := exteriorTrivectorEquiv (n+2) T
    (∀ (d : ℕ) (G : CubicPolynomial (n+2)) (hG : G.IsHomogeneous d), Irreducible G →
      (Casimir.Stable F P hF (embedding G hG).ker ↔ Casimir.Central F P G)) ∧
    (∀ (k m : ℕ) (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2))),
      HasBlockTrivector P b → Casimir.LinearConclusion F P hF b)

theorem casimir : CasimirStatement := by
  intro n F hF hF0 hs T
  have hgrad := (smooth_iff_isolated_gradient F hF hF0).mp hs
  constructor
  · intro d G hG hirr
    rw [← Casimir.hypersurface_eq_ker G hG]
    exact Casimir.stable_iff_central F _ hF0 hF hgrad G hG hirr
  · intro k m b hP
    exact Casimir.linear_conclusion F _ hF0 hF hgrad b hP

end NcCubic.Paper
