/- Scheme smoothness and dimension of the conic at infinity. The chart
argument follows Geometry.ChartComparison for this quadratic degree. -/
module
public import NcCubic.PaperFamilyResidualLeaf

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial AlgebraicGeometry CategoryTheory
open Geometry CanonicalHypersurface ChartComparison
attribute [local instance] MvPolynomial.gradedAlgebra

variable {q : MvPolynomial (Fin 3) ℂ}

/-- Smoothness in the scheme sense, not just the Jacobian test. -/
structure SmoothConic (q : MvPolynomial (Fin 3) ℂ) : Prop where
  degree : q.IsHomogeneous 2
  prime : Prime q
  smooth : Smooth (embedding q degree ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 2)
  integral : IsIntegral (scheme q degree)
  dimension : topologicalKrullDim (scheme q degree) = 1

theorem conic_smooth (hq : q.IsHomogeneous 2) (hn : q ≠ 0)
    (hg : ∀ x, (∀ i, eval x (pderiv i q) = 0) → x = 0) :
    Smooth (embedding q hq ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 2) := by
  let i := embedding q hq
  have hid := idealOfClosedSubscheme_embedding q hq (0 : Fin 3) 1 Fin.zero_ne_one
  apply AffineSmoothness.smooth_of_coefficientMaps
    (i ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 2)
    (fun j => ⟨Stacks.ProjectiveChart.subschemeChart i j,
      Stacks.ProjectiveChart.isAffineOpen_subschemeChart i j⟩)
    (iSup_subschemeChart_eq_top i)
  intro j
  have halg : Algebra.Smooth ℂ
      (AffineChart.CoordinateRing (rename (pivotReindex j) q)) := by
    have hf0 : rename (pivotReindex j) q ≠ 0 := by
      rwa [Ne,rename_eq_zero_iff_of_injective q (pivotReindex j).injective]
    apply AffineChart.smooth_of_isolated_gradient _ hq.rename_isHomogeneous hf0
    intro z hz
    have hzero : z ∘ pivotReindex j = 0 := by
      apply hg
      intro a
      have ha := hz (pivotReindex j a)
      rw [pderiv_rename (pivotReindex j).injective,eval_rename] at ha
      exact ha
    funext a
    obtain ⟨b,rfl⟩ := (pivotReindex j).surjective a
    exact congrFun hzero b
  exact chartCoefficientMap_smooth_of_coordinateRing i j q (d := 2)
    (by simpa using hq) hid

theorem conic (hq : q.IsHomogeneous 2) (hd : (polar q).det ≠ 0) : SmoothConic q := by
  have hp := prime_of_rank hq (by rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin])
  let I := equationIdeal q hq
  have hI : I.toIdeal = Ideal.span {q} := rfl
  have hprime : I.toIdeal.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hdim : ringKrullDim (MvPolynomial (Fin 3) ℂ ⧸ I.toIdeal) = ↑((1:ℕ)+1) := by
    rw [hI]
    exact Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton ℂ _
      (show Nat.card (Fin 3) = 1+2 from by simp) q hp.ne_zero hp.not_isUnit
  have hv (a : Fin 3) : X a - 1 ∉ I.toIdeal := by
    rw [hI,Ideal.mem_span_singleton]
    rintro ⟨v,hv⟩
    have hz := congrArg (aeval (0 : Fin 3 → ℂ)) hv
    rw [map_mul,Join.origin_zero (by decide) hq,zero_mul] at hz
    simp at hz
  have hl : I.toIdeal.height < Nat.card (Fin 3) := by
    refine lt_of_le_of_lt (Ideal.height_span_singleton_le_one hp.not_isUnit) ?_
    simp
  refine ⟨hq,hp,conic_smooth hq hp.ne_zero (isolated hq hd),Join.integral I hl,?_⟩
  simpa using Join.proj_dimension I hdim hv hl

end NcCubic.Paper.Residual
