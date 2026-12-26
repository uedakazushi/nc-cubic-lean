/- Evaluating the actual every-open brackets at complex projective points. -/
module
public import NcCubic.PaperEulerBracket
public import NcCubic.Geometry.HypersurfaceStandardComparison

@[expose] public noncomputable section
namespace NcCubic.ChartEvaluation
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 300000
variable {n : ℕ} {Z : Scheme} {i : Fin (n+1)} {z : CoordinateSpace (n+1)}

abbrev chart (i : Fin (n+1)) : (ProjectiveAmbient n).Opens :=
  Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) ℂ) (X i)

abbrev sections (i : Fin (n+1)) :=
  homogeneousSectionsEquiv (isHomogeneous_X ℂ i) Nat.one_pos

def ratio (i j : Fin (n+1)) : Γ(ProjectiveAmbient n, chart i) :=
  sections i (Stacks.ProjectiveChart.ratio ℂ i j)

def evalLoc (hi : z i ≠ 0) : ChartLocalization i →+* ℂ :=
  IsLocalization.Away.lift (X i) (g := eval z) (by rwa [eval_X, isUnit_iff_ne_zero])

theorem evalLoc_map (hi : z i ≠ 0) (p : CubicPolynomial (n+1)) :
    evalLoc hi (algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) p) = eval z p :=
  IsLocalization.Away.lift_eq _ _ _

def evalChart (hi : z i ≠ 0) : ProjectiveChartRing i →+* ℂ :=
  (evalLoc hi).comp (algebraMap (ProjectiveChartRing i) (ChartLocalization i))

def evalSection (hi : z i ≠ 0) : Γ(ProjectiveAmbient n, chart i) →+* ℂ :=
  (evalChart hi).comp (sections i).symm.toRingHom

theorem evalSection_sections (hi : z i ≠ 0) (a : ProjectiveChartRing i) :
    evalSection hi (sections i a) = evalLoc hi a.val := by
  rw [evalSection, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rfl

theorem evalSection_ratio (hi : z i ≠ 0) (j : Fin (n+1)) :
    evalSection hi (ratio i j) = z j / z i := by
  rw [ratio, evalSection_sections, projectiveRatio_val, eq_div_iff hi]
  have h := congrArg (evalLoc hi)
    (IsLocalization.mk'_spec (ChartLocalization i) (X j) (chartDenominator i))
  rw [map_mul, evalLoc_map, evalLoc_map, eval_X, show (chartDenominator i).val = (X i : CubicPolynomial (n+1)) from rfl, eval_X] at h
  exact h

theorem evalChart_equation (hi : z i ≠ 0)
    (F : CubicPolynomial (n+1)) (hF : F.IsHomogeneous 3) :
    evalChart hi (projectiveEquation F hF i) = eval z F / z i ^ 3 := by
  have hs : (projectiveEquation F hF i).val *
      (algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) (X i))^3 =
      algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) F := by
    change Localization.mk F (⟨(X i)^3,by exact ⟨3,rfl⟩⟩ : Submonoid.powers (X i)) * _ = _
    rw [Localization.mk_eq_mk', ← map_pow]
    exact IsLocalization.mk'_spec (ChartLocalization i) F
      (⟨(X i)^3,by exact ⟨3,rfl⟩⟩ : Submonoid.powers (X i))
  have e := congrArg (evalLoc hi) hs
  rw [map_mul, map_pow, evalLoc_map, eval_X, evalLoc_map] at e
  exact (eq_div_iff (pow_ne_zero 3 hi)).mpr e

theorem eval_ambient_ratio (hi : z i ≠ 0)
    (q : Fin (n+1) → Fin (n+1) → CubicPolynomial (n+1))
    (hd : ∀ j l, (q j l).IsHomogeneous 2) (hs : ∀ j l, q l j = -q j l)
    (j l : Fin (n+1)) :
    evalSection hi ((ambientProjectiveBracket q hd).bracket (chart i) (ratio i j) (ratio i l)) =
      eval z (eulerWedge2 q i j l) / z i ^ 3 := by
  have h := congrArg (evalLoc hi) (Paper.Euler.ratio_numerator q hs i j l)
  rw [map_mul, map_pow, evalLoc_map, evalLoc_map, eval_X] at h
  rw [ratio, ratio, Paper.Euler.chart_bracket, evalSection_sections,
    HomogeneousBasic.bracket_val, projectiveRatio_val, projectiveRatio_val,
    eq_div_iff (pow_ne_zero 3 hi), mul_comm]
  exact h.symm

variable (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (F : CubicPolynomial (n+1)) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})

def evalOnX (hi : z i ≠ 0) (hz : eval z F = 0) :
    Γ(Z,Stacks.ProjectiveChart.subschemeChart ι i) →+* ℂ :=
  (Ideal.Quotient.lift (Ideal.span {projectiveEquation F hF i}) (evalChart hi)
    (by change Ideal.span {projectiveEquation F hF i} ≤ RingHom.ker (evalChart hi)
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
          evalChart_equation, hz, zero_div])).comp
    (projectiveHypersurfaceChartSectionsEquiv ι F hF hideal i).symm.toRingHom

theorem evalOnX_pullback (hi : z i ≠ 0) (hz : eval z F = 0)
    (a : Γ(ProjectiveAmbient n,chart i)) :
    evalOnX ι F hF hideal hi hz ((ι.app (chart i)).hom a) = evalSection hi a := by
  obtain ⟨x,rfl⟩ := (sections i).surjective a
  rw [evalSection_sections, ← projectiveHypersurfaceChartSectionsEquiv_mk ι F hF hideal,
    evalOnX, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rfl

theorem ambient_standard (P : Trivector (n+1)) (a b : Γ(ProjectiveAmbient n,chart i)) :
    (contractionProjectiveBracket F P hF).bracket (chart i) a b =
      projectiveSectionBracket F P hF i a b := by
  obtain ⟨x,rfl⟩ := (sections i).surjective a
  obtain ⟨y,rfl⟩ := (sections i).surjective b
  rw [contractionProjectiveBracket, Paper.Euler.chart_bracket,
    ← homogeneousSectionBracket_standard, HomogeneousSections.bracket_equiv]

theorem eval_hypersurface_pullback (hi : z i ≠ 0) (hz : eval z F = 0)
    (P : Trivector (n+1)) (a b : Γ(ProjectiveAmbient n,chart i)) :
    evalOnX ι F hF hideal hi hz
      ((hypersurfaceGlobalBracket ι F P hF hideal).bracket _
        ((ι.app (chart i)).hom a) ((ι.app (chart i)).hom b)) =
      evalSection hi ((contractionProjectiveBracket F P hF).bracket (chart i) a b) := by
  rw [hypersurfaceGlobalBracket_standard_pullback, evalOnX_pullback, ambient_standard]

end NcCubic.ChartEvaluation
