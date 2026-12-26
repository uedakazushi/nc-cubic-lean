/- The equation of X vanishes on C, and each opposite ternary cubic
is in the third power of the ideal of C on the corresponding standard open. -/
module
public import NcCubic.SplitLiftUnion
public import NcCubic.SplitLiftLocal
public import NcCubic.LiftingCorrect

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open MvPolynomial AlgebraicGeometry CategoryTheory
open Geometry.ProjectiveCoordinateDerivatives Geometry.AffineSmoothness
open Lifting (P Xeq loc aff polynomial Inside Correct Along restriction base)
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

theorem kill (s t : Fin 2) : ellipticMap e hg s (term e hg t).val = 0 := by
  rw [ellipticMap,GradedRingHom.comp_apply]
  by_cases h : s = t
  · subst t
    change Ideal.Quotient.mk (planeIdeal hg s).toIdeal (toPlane e s (rename (xy e s) (g s))) = 0
    rw [toPlane_extend,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · rw [other e hg h,map_zero]

theorem inside : Inside (I e hg) (F e hg) := by
  apply Scheme.IdealSheafData.le_of_iSup_eq_top aff Lifting.union_charts
  intro j
  obtain ⟨s,i,rfl⟩ := cases_xy e j
  rw [Lifting.equation,Ideal.span_singleton_le_iff_mem,I_open,F,local_mem]
  apply to_ideal e hg s _ _ (show (sum e hg).val.IsHomogeneous 3 from (sum e hg).property)
  change ellipticMap e hg s ((term e hg 0).val + (term e hg 1).val) = _
  rw [map_add,kill,kill,add_zero]

theorem third {s t : Fin 2} (h : s ≠ t) (i : Fin 3) :
    loc 3 (xy e s i) (polynomial (term e hg t)) ∈ ((I e hg).ideal (aff (xy e s i)))^3 := by
  rw [local_mem,I_open]
  let j := xy e s i
  let f := (normal j).comp (rename (xy e t)).toRingHom
  have hle : (Split.varIdeal ℂ).map f ≤ (K e hg s).ideal (aff j) := by
    rw [Ideal.map_le_iff_le_comap,Split.varIdeal,Ideal.span_le]
    rintro _ ⟨k,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_comap]
    change normal j (rename (xy e t) (X k)) ∈ _
    rw [rename_X]
    exact to_ideal e hg s j _ (isHomogeneous_X _ _) (other_zero e hg h.symm k)
  have hv := Ideal.mem_map_of_mem f (Split.varIdeal_three (Split.ternary_degree hg t))
  rw [Ideal.map_pow] at hv
  exact Ideal.pow_right_mono hle 3 hv

def number (s : Fin 2) : ℂ := if s = 0 then 0 else 1

theorem correction (s : Fin 2) (i : Fin 3) :
    Correct (I e hg) (F e hg) 3 (G e hg) (xy e s i)
      (coefficientMap (base 5) (coordinateOpen (xy e s i)) (number s)) := by
  unfold Correct
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [show number 0 = 0 by simp [number],map_zero,mul_zero,sub_zero]
    exact third e hg Fin.zero_ne_one i
  · rw [show number 1 = 1 by simp [number],map_one,mul_one,F,sum,map_add,Lifting.loc_add,G,
      add_comm (loc 3 _ _) _,← sub_sub,sub_self,zero_sub]
    exact Submodule.neg_mem _ (third e hg (Ne.symm Fin.zero_ne_one) i)

theorem triple : Along (I e hg) (F e hg) 3 (restriction (F e hg) (G e hg)) := by
  apply (Lifting.correct_iff _ _ _ _ (ne e hg)).mpr
  intro j
  obtain ⟨s,i,rfl⟩ := cases_xy e j
  exact ⟨_,correction e hg s i⟩

end NcCubic.Paper.SplitLift
