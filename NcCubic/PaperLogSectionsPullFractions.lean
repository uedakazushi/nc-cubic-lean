/- Pullback of a homogeneous fraction by the closed immersion of
the cubic is the same fraction taken modulo the equation. -/
module
public import NcCubic.PaperLogSectionsPullForms
public import NcCubic.PaperLogSectionsBundles

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank LowTwist
open Fibres.Weighted (ambient ambientToCoeff cubic cubicToCoeff cubicIdeal)
open Stacks.HomogeneousIdeal (quotientGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {k m p : ℕ}

namespace Pullback
open Stacks.HomogeneousIdeal (quotientMk surjective_quotientMk)

variable (F : Poly (k+1) m) (a : BlockIndex (k+1) m)

abbrev ι : cubic F ⟶ ambient (k+1) m := Join.inclusion (cubicIdeal F)

theorem read {d : ℕ} {g : Poly (k+1) m} (hg : g.IsHomogeneous d) :
    ((ι F).app ((ambientModel (k+1) m).atlas.U a)).hom
      ((ambientModel (k+1) m).atlas.read a ((ambientModel (k+1) m).polynomial hg)) =
      (cubicModel F).atlas.read a ((cubicModel F).polynomial hg) := by
  let ψ := quotientMk (cubicIdeal F)
  let hψ := Proj.irrelevant_le_map_of_surjective ψ (surjective_quotientMk _)
  have h := Proj.awayToSection_comp_appLE ψ hψ (isHomogeneous_X ℂ a)
  let v := HomogeneousLocalization.Away.mk (homogeneousSubmodule (BlockIndex (k+1) m) ℂ)
    (isHomogeneous_X ℂ a) d g (by simpa using hg)
  refine (congrArg (fun e => CommRingCat.Hom.hom e v) h).trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
    Function.comp_apply, v, HomogeneousLocalization.Away.map_mk]
  rfl

variable {d : Unit ⊕ Fin p → ℕ} {g : Unit ⊕ Fin p → Poly (k+1) m}
    (hg : ∀ j, (g j).IsHomogeneous (d j))

theorem coefficient :
    sectionMap (ι F) (formsMap (ι F) (ambientToCoeff (k+1) m) p)
      ((ambientModel (k+1) m).atlas.U a)
      ((ambientModel (k+1) m).atlas.coefficient a (ambientToCoeff (k+1) m)
        (degrees d) ((ambientModel (k+1) m).tuple hg)) =
      (cubicModel F).atlas.coefficient a (cubicToCoeff F) (degrees d)
        ((cubicModel F).tuple hg) := by
  rw [Atlas.coefficient,localForm_map]
  exact congrArg (localForm (cubicToCoeff F) (degrees d) (U := (cubicModel F).atlas.U a))
    (funext fun j => read F a (hg ((firstIndex p).symm j)))

end Pullback

end NcCubic.Paper.Log.Sections
