/- The coordinate change acts on each homogeneous prime coming
from a vector exactly as the given basis does. -/
module
public import NcCubic.PaperFibresCoordinateIso
public import NcCubic.RatioRank

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted.Coordinates
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading quotientMk mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open Geometry.CanonicalHypersurface (embedding equationIdeal)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {k m N n : ℕ}

def atVector (x : CoordinateSpace N) (hx : x ≠ 0) : standard N where
  asHomogeneousIdeal := (RingHom.ker (eval x)).homogeneousCore (homogeneousSubmodule _ ℂ)
  isPrime := (RingHom.ker_isPrime (eval x)).homogeneousCore
  not_irrelevant_le h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    apply hi
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule (Fin N) ℂ)
      Nat.one_pos (isHomogeneous_X ℂ i))
    exact (eval_X (f := x) i).symm.trans
      (Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval x)) hm)

theorem mem_atVector {x : CoordinateSpace N} {hx : x ≠ 0} {d : ℕ} {g : CubicPolynomial N}
    (hg : g.IsHomogeneous d) :
    g ∈ (atVector x hx).asHomogeneousIdeal ↔ eval x g = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval x)) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hg⟩ h⟩

theorem coordinate_point (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (x : Space k m) (hx : x ≠ 0) :
    (ambientIso b).hom (sourcePoint x hx) =
      atVector (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.mpr hx) := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d g hg
  change polynomialInBasis g b ∈ (sourcePoint x hx).asHomogeneousIdeal ↔ _
  rw [mem_sourcePoint (BlockHessian.homogeneous_in_basis hg b),eval_inBasis,mem_atVector hg]

variable (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace N))
    {F : CubicPolynomial N} (hF : F.IsHomogeneous 3)

theorem cubic_atVector (x : Space (k+1) m) (hx : x ≠ 0) (hz : eval (b.equivFun.symm x) F = 0) :
    ∃ u : cubic (polynomialInBasis F b),
      Join.inclusion (cubicIdeal (polynomialInBasis F b)) u = sourcePoint x hx ∧
      embedding F hF ((cubicIso b F hF).hom u) =
        atVector (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.mpr hx) := by
  obtain ⟨u,hu⟩ := (cubic_point hx (BlockHessian.homogeneous_in_basis hF b)).mpr
    ((eval_inBasis b x F).trans hz)
  refine ⟨u,hu,?_⟩
  rw [← Scheme.Hom.comp_apply,cubicIso_inclusion,Scheme.Hom.comp_apply,hu,coordinate_point]

end NcCubic.Paper.Fibres.Weighted.Coordinates
