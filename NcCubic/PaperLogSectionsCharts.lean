/- The ambient polynomial ring and the cubic coordinate ring in
the block basis. The coefficient morphisms are those of the rational
first-integral diagram. -/
module
public import NcCubic.PaperLogSectionsModel
public import NcCubic.PaperFibresOver
public import NcCubic.PaperLogRestriction

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank TrivSqZeroExt LowTwist
open LowTwist.Variety (Jet pair coeff)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k m p : ℕ}

open Fibres.Weighted (ambientToCoeff ambientConstants cubicToCoeff cubicConstants
  cubicToCoeff_eq cubicConstants_val cubicIdeal cubicIdeal_eq)
open Stacks.HomogeneousIdeal (quotientGrading mk_mem_quotientGrading)

def ambientModel (k m : ℕ) : Model k m (homogeneousSubmodule (BlockIndex k m) ℂ) where
  proj := ambientToCoeff k m
  π := RingHom.id _
  onto := Function.surjective_id
  homogeneous hg := hg
  cover := by
    refine Proj.iSup_basicOpen_eq_top _ _ ?_
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    exact fun _ hd _ hg =>
      Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hg
  constants := ambientConstants k m
  constant _ := rfl
  over := rfl

def cubicModel (F : Poly (k+1) m) : Model (k+1) m (quotientGrading (cubicIdeal F)) where
  proj := cubicToCoeff F
  π := Ideal.Quotient.mk (cubicIdeal F).toIdeal
  onto := Ideal.Quotient.mk_surjective
  homogeneous hg := mk_mem_quotientGrading _ hg
  cover := Proj.iSup_basicOpen_eq_top _ _ (ResidualZero.spans _)
  constants := cubicConstants F
  constant c := (cubicConstants_val F c).symm
  over := cubicToCoeff_eq F

variable (a : BlockIndex (k+1) m) (x : Space (k+1) m) (v : Fin p → Space (k+1) m)
    (ha : x a ≠ 0)

include ha in
theorem ambientTest :
    (ambientModel (k+1) m).Test a (normalize a x) (fun j => changeTangent a x (v j)) := by
  refine ⟨normalize_apply a x ha,fun i => changeTangent_apply a x _ ha,?_,fun i => ?_⟩
  all_goals
    intro g hg
    change g = 0 at hg
    subst g
    exact Ideal.zero_mem _

variable {F : Poly (k+1) m} (hF : F.IsHomogeneous 3)
    (hx : eval x F = 0) (hv : ∀ j, differential F x (v j) = 0)

include ha hF hx hv in
theorem cubicTest :
    (cubicModel F).Test a (normalize a x) (fun j => changeTangent a x (v j)) := by
  have he : eval (normalize a x) F = 0 := by
    rw [normalize,homogeneous_eval hF,hx,mul_zero]
  have hk : RingHom.ker (cubicModel F).π = Ideal.span {F} :=
    Ideal.mk_ker.trans (cubicIdeal_eq hF)
  refine ⟨normalize_apply a x ha,fun i => changeTangent_apply a x _ ha,?_,fun i => ?_⟩
  · rw [hk,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,he]
  · rw [hk,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    apply TrivSqZeroExt.ext
    · exact he
    · change differential F (normalize a x) (changeTangent a x (v i)) = 0
      rw [normal_transition hF x hx,hv,mul_zero]

end NcCubic.Paper.Log.Sections
