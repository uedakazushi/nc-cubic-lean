/- Under the smooth block hypotheses, both sections are nonzero.
One normalized test suffices. Its vectors are supplied by the explicit
surjectivity on the first-integral charts. -/
module
public import NcCubic.PaperLogSectionsBundles
public import NcCubic.PaperLogSectionsZero
public import NcCubic.PaperLogSectionsMinor
public import NcCubic.PaperFibres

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

open Fibres
variable {n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : F = ∑ s, part f s)
    (hi : FirstIntegrals n F f hf) (hF : F.IsHomogeneous 3)

include hsum hi in
theorem ambient_nonzero (e : Unit ⊕ Fin p ≃ Base (k+1) m)
    {β : Γ(ambientSheaf (k+1) m p,⊤)} (hβ : AmbientCoefficients hf e β) : β ≠ 0 := by
  obtain ⟨_,_,⟨B⟩⟩ := hi.ambient.existence
  obtain ⟨_,_,_,⟨x,hx,h⟩,hreg,_⟩ := (hi.ambientChart _ B).2.1
  obtain ⟨hx',hr,hp⟩ := hreg x hx h
  obtain ⟨v,_,hn⟩ := nonzero_at (system f) x (fun _ => True) e
    (fun z => by obtain ⟨v,hv⟩ := dvalues_surjective hsum x hr.1 z; exact ⟨v,trivial,hv⟩)
    (weight_system hf) B.pivot hp
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx'
  have he := ambient_value hf e hβ a x ha v
  rw [quotientForm_apply] at he
  intro hz
  rw [hz,ambientEval,Model.homogeneousValue_zero] at he
  exact hn he.symm

include hsum hi hF in
theorem cubic_nonzero (e : Unit ⊕ Fin p ≃ Base k m)
    {α : Γ(cubicSheaf F p,⊤)} (hα : CubicCoefficients hf F e α) : α ≠ 0 := by
  obtain ⟨_,_,⟨B⟩⟩ := hi.restricted.existence
  obtain ⟨_,_,_,⟨x,hx,h⟩,hreg,_⟩ := (hi.cubicChart _ B).2.1
  obtain ⟨hx',hr,hp⟩ := hreg x hx h
  obtain ⟨v,hv,hn⟩ := nonzero_at (truncated f) x (fun v => differential F x v = 0) e
    (truncated_surjective hsum x hr.1) (weight_truncated hf) B.pivot hp
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx'
  have he := cubic_value hf hF e hα a x ha hx v hv
  rw [onCubic_apply] at he
  intro hz
  rw [hz,cubicEval,Model.homogeneousValue_zero] at he
  exact hn he.symm

end NcCubic.Paper.Log.Sections
