/- A quadratic skew array on a vector space, evaluated on ratios of
arbitrary linear forms in a common projective basic open. -/
module
public import NcCubic.Geometry.HomogeneousSectionNaturality
public import NcCubic.PaperThickeningChart
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.BondalRatio
open AlgebraicGeometry MvPolynomial Geometry Geometry.HomogeneousBasic
open DegreeOneChart HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {N n : ℕ}

private theorem numerator (Q : Fin N → Fin N → CubicPolynomial N)
    (hQ : ∀ i j, Q j i = - Q i j) (h u v : CubicPolynomial N) :
    bracketNumerator Q h u v 1 1 =
      h * (h * bracketFromCoefficients Q u v - u * bracketFromCoefficients Q h v +
        v * bracketFromCoefficients Q h u) := by
  let B := bracketFromCoefficients Q
  have hz : B h h = 0 := CharZero.eq_neg_self_iff.mp (bracket_skew Q hQ h h)
  calc
    _ = h * (h * B u v - u * B h v - v * B u h) + u * v * B h h := by
      simp only [bracketNumerator,derivativeNumerator,Nat.cast_one,map_one,one_mul,
        B,bracketFromCoefficients,Finset.mul_sum,← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      have he : B u h = - B h u := bracket_skew Q hQ h u
      rw [hz,he,mul_zero,add_zero,mul_neg,sub_neg_eq_add]

private theorem dehom_val {h u : CubicPolynomial N} {d : ℕ} (hh : h.IsHomogeneous 1)
    (hu : u.IsHomogeneous d) :
    (algebraMap (CubicPolynomial N) (Localization.Away h) h)^d *
      (dehom (homogeneousSubmodule (Fin N) ℂ) hh u).val = algebraMap _ _ u := by
  rw [dehom_of_mem _ _ hu,Away.val_mk,Localization.mk_eq_mk',← map_pow,mul_comm]
  exact IsLocalization.mk'_spec _ _ _

private theorem on_fractions (Q : Fin N → Fin N → CubicPolynomial N)
    (h2 : ∀ i j, (Q i j).IsHomogeneous 2) (hQ : ∀ i j, Q j i = - Q i j)
    {h u v : CubicPolynomial N} (hh : h.IsHomogeneous 1) (hu : u.IsHomogeneous 1)
    (hv : v.IsHomogeneous 1) :
    let r := dehom (homogeneousSubmodule (Fin N) ℂ) hh
    HomogeneousBasic.bracket Q h2 Nat.one_pos hh (r u) (r v) =
      r (h * bracketFromCoefficients Q u v - u * bracketFromCoefficients Q h v +
        v * bracketFromCoefficients Q h u) := by
  intro r
  have hr : r h = 1 := dehom_self _ hh
  have hd := bracketNumerator_homogeneous Q h2 Nat.one_pos Nat.one_pos Nat.one_pos hh hu hv
  have ht : IsUnit (algebraMap (CubicPolynomial N) (Localization.Away h) h) :=
    IsLocalization.Away.algebraMap_isUnit _
  have H : HomogeneousBasic.bracket Q h2 Nat.one_pos hh (r u) (r v) =
      r (bracketNumerator Q h u v 1 1) := by
    apply HomogeneousLocalization.val_injective
    apply (ht.pow (1+1+2)).mul_left_cancel
    rw [bracket_val]
    exact (bracket_cleared Q Nat.one_pos Nat.one_pos _ _ (dehom_val hh hu)
      (dehom_val hh hv)).trans (dehom_val hh hd).symm
  rw [H,numerator Q hQ,map_mul,hr,one_mul]

/-- The homogeneous section on the complement of a hyperplane obtained
by dehomogenizing a polynomial. -/
def linearChart {h : CubicPolynomial (n+1)} (hh : h.IsHomogeneous 1) :
    CubicPolynomial (n+1) →+* Γ(ProjectiveAmbient n,
      Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) ℂ) h) :=
  (homogeneousSectionsEquiv hh Nat.one_pos).toRingHom.comp
    (dehom (homogeneousSubmodule (Fin (n+1)) ℂ) hh)

/-- This computes the actual section bracket even without a Jacobi identity. -/
theorem linearChart_bracket (Q : Fin (n+1) → Fin (n+1) → CubicPolynomial (n+1))
    (h2 : ∀ i j, (Q i j).IsHomogeneous 2) (hQ : ∀ i j, Q j i = - Q i j)
    {h u v : CubicPolynomial (n+1)} (hh : h.IsHomogeneous 1) (hu : u.IsHomogeneous 1)
    (hv : v.IsHomogeneous 1) :
    (ambientProjectiveBracket Q h2).bracket _ (linearChart hh u) (linearChart hh v) =
      linearChart hh (h * bracketFromCoefficients Q u v - u * bracketFromCoefficients Q h v +
        v * bracketFromCoefficients Q h u) := by
  rw [ambientProjectiveBracket_basic Q h2 Nat.one_pos hh]
  let r := dehom (homogeneousSubmodule (Fin (n+1)) ℂ) hh
  exact (HomogeneousSections.bracket_equiv Q h2 Nat.one_pos hh (r u) (r v)).trans
    (congrArg (homogeneousSectionsEquiv hh Nat.one_pos) (on_fractions Q h2 hQ hh hu hv))

end NcCubic.Paper.BondalRatio
