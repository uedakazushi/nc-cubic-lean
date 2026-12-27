/- A-v66, prop:pg-log. Global sections of the actual sheaves of
twisted differential forms on projective space and on the projective
cubic. The defining polynomials are expressed in the block basis. -/
module
public import NcCubic.PaperLogDisplay
public import NcCubic.PaperLogSectionsFormula
public import NcCubic.PaperLogSectionsDLog
public import NcCubic.PaperLogSectionsPullback

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface LowTwist
open BlockRank JacobianBlocks MvPolynomial
open Fibres.Weighted (ambientToCoeff cubicToCoeff cubicIdeal)
open Stacks.HomogeneousIdeal (quotientGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Log.Sections
variable {k m : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}

/-- In the same convention as `Log.Display`, the number of cubic
blocks is k+1. Fixing the order of the factors fixes the orientation
of the volume calculation. The global coefficients, their evaluations,
nonvanishing, exterior powers, pullback and logarithmic formulas all
refer to the Serre twists for the standard grading. -/
structure Realization (hF : F.IsHomogeneous 3) (hf : ∀ j, (f j).IsHomogeneous 3) : Prop where
  ambient : ∀ e : Unit ⊕ Fin (m+k) ≃ Base (k+1) m,
    ∃! β : Γ(tensor (differentialForms (ambientToCoeff (k+1) m) (m+k))
      (twistingSheaf (homogeneousSubmodule (BlockIndex (k+1) m) ℂ) ((3*(k+1)+m : ℕ) : ℤ)),⊤),
      AmbientForm F hf (Equiv.refl _) e β
  cubic : ∀ e : Unit ⊕ Fin (m+k-1) ≃ Base k m,
    ∃! α : Γ(tensor (differentialForms (cubicToCoeff F) (m+k-1))
      (twistingSheaf (quotientGrading (cubicIdeal F)) ((3*(k+1)+m-3 : ℕ) : ℤ)),⊤),
      CubicForm hF hf (Equiv.refl _) e α
  restriction : ∀ e : Unit ⊕ Fin (m+k-1) ≃ Base k m, ∀ α : Γ(cubicSheaf F (m+k-1),⊤),
    CubicForm hF hf (Equiv.refl _) e α →
    ∃! τ : Γ(truncatedSheaf k m (m+k-1),⊤), TruncatedLift hf (Equiv.refl _) e α τ
  logarithmic : GlobalLogs F f hf
  sheafLogarithmic : SheafLogs F f hf

theorem realize {n : ℕ} (hF : F.IsHomogeneous 3) (hf : ∀ j, (f j).IsHomogeneous 3)
    (hsum : F = ∑ j, part f j) (hi : Fibres.FirstIntegrals n F f hf) : Realization hF hf where
  ambient := ambient_unique hf (Equiv.refl _) hsum hi
  cubic := cubic_unique hf hF (Equiv.refl _) hsum hi
  restriction _ _ hα := hα.truncated_lift
  logarithmic := globalLogs hf hsum hi
  sheafLogarithmic := (globalLogs hf hsum hi).sheafLogs

end Log.Sections

end NcCubic.Paper
