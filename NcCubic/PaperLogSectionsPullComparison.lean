/- Restriction of horizontal forms of arbitrary homogeneous
polynomials. Both the relative cotangent map and the map on the twist
are applied before taking global sections. -/
module
public import NcCubic.PaperLogSectionsPullTensor
public import NcCubic.PaperLogSectionsPullFrame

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

variable (F : Poly (k+1) m) (p t : ℕ)

abbrev source (k m p t : ℕ) := Atlas.bundle (ambientToCoeff (k+1) m) p t
abbrev target (p t : ℕ) := Atlas.bundle (cubicToCoeff F) p t

def restriction : (Scheme.Modules.pullback (ι F)).obj (source k m p t) ⟶ target F p t :=
  tensorMap (ι F) (formsMap (ι F) (ambientToCoeff (k+1) m) p) (twist F t).hom

def pull : Γ(source k m p t,⊤) →+ Γ(target F p t,⊤) :=
  sectionMap (ι F) (restriction F p t) ⊤

variable {p}
    {d : Unit ⊕ Fin p → ℕ} {g : Unit ⊕ Fin p → Poly (k+1) m}
    (hg : ∀ j, (g j).IsHomogeneous (d j))

theorem piece (a : BlockIndex (k+1) m) :
    sectionMap (ι F) (restriction F p t) ((ambientModel (k+1) m).atlas.U a)
      ((ambientModel (k+1) m).atlas.piece a (ambientToCoeff (k+1) m) t
        (degrees d) ((ambientModel (k+1) m).tuple hg)) =
    (cubicModel F).atlas.piece a (cubicToCoeff F) t (degrees d) ((cubicModel F).tuple hg) := by
  rw [restriction,Atlas.piece,tensorMap_tmul]
  exact congrArg₂ (tmul (differentialForms (cubicToCoeff F) p)
    (Atlas.line (𝒜 := quotientGrading (cubicIdeal F)) t) (U := (cubicModel F).atlas.U a))
    (coefficient F a hg) (frame F a t)

theorem represents {τ : Γ(source k m p t,⊤)}
    (hτ : (ambientModel (k+1) m).Represents hg t τ) :
    (cubicModel F).Represents hg t (pull F p t τ) := by
  intro a
  refine (sectionMap_res (ι F) (restriction F p t)
    (show (ambientModel (k+1) m).atlas.U a ≤ ⊤ from le_top) τ).trans ?_
  exact (congrArg (sectionMap (ι F) (restriction F p t) ((ambientModel (k+1) m).atlas.U a))
    (hτ a)).trans (piece F t hg a)

theorem pull_eq {τ : Γ(source k m p t,⊤)} {α : Γ(target F p t,⊤)}
    (ht : ∑ j, d j = t) (hτ : (ambientModel (k+1) m).Represents hg t τ)
    (hα : (cubicModel F).Represents hg t α) :
    pull F p t τ = α :=
  ((cubicModel F).existsUnique hg t ht).unique (represents F t hg hτ) hα

end Pullback

end NcCubic.Paper.Log.Sections
