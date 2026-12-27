/- The standard projective target is reduced and proper over its
coefficient field. These facts allow comparison of morphisms on
the entire scheme by their geometric values. -/
module
public import NcCubic.PaperFibresOrdinary
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

theorem ordinaryConstants_bijective : Function.Bijective (ordinaryConstants k) := by
  constructor
  · intro x y e
    exact C_injective _ _ (congrArg Subtype.val e)
  · rintro ⟨p,hp⟩
    have he : p.totalDegree = 0 :=
      (totalDegree_zero_iff_isHomogeneous _).mpr hp
    exact ⟨p.coeff 0,Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp he).symm⟩

theorem ordinaryProper : IsProper (ordinaryToCoeff k) := by
  let e := RingEquiv.ofBijective (ordinaryConstants k) (ordinaryConstants_bijective k)
  have h : ordinaryToCoeff k =
      Proj.toSpecZero (ordinaryGrading k) ≫ Spec.map e.toCommRingCatIso.hom := rfl
  have : Algebra.FiniteType (ordinaryGrading k 0) (MvPolynomial (Base k 0) ℂ) := by
    refine ⟨Subalgebra.fg_def.mpr ⟨_,Set.finite_range X,eq_top_iff.mpr ?_⟩⟩
    rintro p -
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (ordinaryConstants k a)
    | add _ _ ha hb => exact add_mem ha hb
    | mul_X _ j h => exact mul_mem h (Algebra.subset_adjoin ⟨j,rfl⟩)
  rw [h]
  infer_instance

theorem ordinaryReduced : AlgebraicGeometry.IsReduced (ordinaryScheme k) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro p
  have := p.isPrime
  let S := p.asHomogeneousIdeal.toIdeal.primeCompl
  let L := HomogeneousLocalization (ordinaryGrading k) S
  have : _root_.IsReduced L :=
    isReduced_of_injective (algebraMap L (Localization S))
      (HomogeneousLocalization.val_injective _)
  let e := Proj.stalkIso' (ordinaryGrading k) p
  exact isReduced_of_injective e e.injective

end NcCubic.Paper.Fibres.Weighted
