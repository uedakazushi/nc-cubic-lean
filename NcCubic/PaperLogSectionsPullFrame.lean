/- The canonical isomorphism between the inverse image of
𝒪(t) and the Serre twist on the cubic preserves the coordinate
frames. This specifies the scalar used to compare contractions. -/
module
public import NcCubic.PaperLogSectionsPullFractions
public import NcCubic.PaperLogSectionsPullFrameGeneric

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank LowTwist
open Fibres.Weighted (ambient ambientToCoeff cubic cubicToCoeff cubicIdeal)
open Stacks.HomogeneousIdeal (quotientGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {k m p : ℕ}

namespace Pullback
open Stacks.HomogeneousIdeal (quotientMk surjective_quotientMk)

variable (F : Poly (k+1) m) (a : BlockIndex (k+1) m) (t : ℕ)

def comparison :
    Atlas.TwistComparison (ambientModel (k+1) m).atlas (cubicModel F).atlas (ι F) t :=
  (ambientModel (k+1) m).atlas.comparison (quotientMk (cubicIdeal F))
    (Proj.irrelevant_le_map_of_surjective _ (surjective_quotientMk _)) (surjective_quotientMk _)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (BlockIndex (k+1) m) ℂ)
    (cubicModel F).cover t

abbrev twist := (comparison F t).iso

theorem frame :
    sectionMap (ι F) (twist F t).hom ((ambientModel (k+1) m).atlas.U a)
      ((ambientModel (k+1) m).atlas.frame a t le_rfl) =
    (cubicModel F).atlas.frame a t le_rfl :=
  (comparison F t).frame a

end Pullback

end NcCubic.Paper.Log.Sections
