/- The two sheaves on projective space and on the cubic in block
coordinates, with their original structure morphisms to Spec ℂ. The
homogeneous evaluations take the section, a nonzero representative
of the projective point and a tuple of tangent representatives. -/
module
public import NcCubic.PaperLogSectionsNormalized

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

abbrev ambientSheaf (k m p : ℕ) : (ambient k m).Modules :=
  tensor (differentialForms (ambientToCoeff k m) p)
    (twistingSheaf (homogeneousSubmodule (BlockIndex k m) ℂ) ((3*k+m : ℕ) : ℤ))

abbrev cubicSheaf (F : Poly (k+1) m) (p : ℕ) : (cubic F).Modules :=
  tensor (differentialForms (cubicToCoeff F) p)
    (twistingSheaf (quotientGrading (cubicIdeal F)) ((3*(k+1)+m-3 : ℕ) : ℤ))

variable {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3)

def ambientEval (β : Γ(ambientSheaf (k+1) m p,⊤)) (a : BlockIndex (k+1) m)
    (x : Space (k+1) m) (ha : x a ≠ 0) (v : Fin p → Space (k+1) m) : ℂ :=
  (ambientModel (k+1) m).homogeneousValue a x v (3*(k+1)+m) (ambientTest a x v ha) β

def cubicEval (hF : F.IsHomogeneous 3) (α : Γ(cubicSheaf F p,⊤)) (a : BlockIndex (k+1) m)
    (x : Space (k+1) m) (ha : x a ≠ 0) (hx : eval x F = 0)
    (v : Fin p → Space (k+1) m) (hv : ∀ i, differential F x (v i) = 0) : ℂ :=
  (cubicModel F).homogeneousValue a x v (3*(k+1)+m-3) (cubicTest a x v ha hF hx hv) α

include hf in
theorem homogeneous_ambient (e : Unit ⊕ Fin p ≃ Base (k+1) m) (i : Unit ⊕ Fin p) :
    ((system f ∘ e) i).IsHomogeneous ((weight ∘ e) i) := weight_system hf _

include hf in
theorem homogeneous_cubic (e : Unit ⊕ Fin p ≃ Base k m) (i : Unit ⊕ Fin p) :
    ((truncated f ∘ e) i).IsHomogeneous ((weight ∘ e) i) := weight_truncated hf _

theorem ambient_sum (e : Unit ⊕ Fin p ≃ Base (k+1) m) :
    ∑ i, (weight ∘ e) i = 3*(k+1)+m := (e.sum_comp _).trans weight_sum

theorem cubic_sum (e : Unit ⊕ Fin p ≃ Base k m) :
    ∑ i, (weight ∘ e) i = 3*(k+1)+m-3 := by
  rw [show 3*(k+1)+m-3 = 3*k+m by omega]
  exact (e.sum_comp _).trans weight_sum

def AmbientCoefficients (e : Unit ⊕ Fin p ≃ Base (k+1) m)
    (β : Γ(ambientSheaf (k+1) m p,⊤)) : Prop :=
  (ambientModel (k+1) m).Represents (homogeneous_ambient hf e) (3*(k+1)+m) β

def CubicCoefficients (F : Poly (k+1) m) (e : Unit ⊕ Fin p ≃ Base k m)
    (α : Γ(cubicSheaf F p,⊤)) : Prop :=
  (cubicModel F).Represents (homogeneous_cubic hf e) (3*(k+1)+m-3) α

theorem ambient_section (e : Unit ⊕ Fin p ≃ Base (k+1) m) :
    ∃! β : Γ(ambientSheaf (k+1) m p,⊤), AmbientCoefficients hf e β :=
  (ambientModel (k+1) m).existsUnique (homogeneous_ambient hf e) _ (ambient_sum e)

theorem cubic_section (F : Poly (k+1) m) (e : Unit ⊕ Fin p ≃ Base k m) :
    ∃! α : Γ(cubicSheaf F p,⊤), CubicCoefficients hf F e α :=
  (cubicModel F).existsUnique (homogeneous_cubic hf e) _ (cubic_sum e)

theorem ambient_value (e : Unit ⊕ Fin p ≃ Base (k+1) m)
    {β : Γ(ambientSheaf (k+1) m p,⊤)} (hβ : AmbientCoefficients hf e β)
    (a : BlockIndex (k+1) m) (x : Space (k+1) m) (ha : x a ≠ 0) (v : Fin p → Space (k+1) m) :
    ambientEval β a x ha v =
      quotientForm (system f ∘ e) x (fun i => (ℂ ∙ x).mkQ (v i)) :=
  (ambientModel (k+1) m).homogeneousValue_eq a x v _ ha (ambientTest a x v ha)
    (homogeneous_ambient hf e) (ambient_sum e) hβ

theorem cubic_value (e : Unit ⊕ Fin p ≃ Base k m)
    {α : Γ(cubicSheaf F p,⊤)} (hα : CubicCoefficients hf F e α)
    (a : BlockIndex (k+1) m) (x : Space (k+1) m) (ha : x a ≠ 0) (hx : eval x F = 0)
    (v : Fin p → Space (k+1) m) (hv : ∀ i, differential F x (v i) = 0) :
    cubicEval hF α a x ha hx v hv =
      onCubic F (quotientForm (truncated f ∘ e)) x (fun i => tangentClass F x (v i) (hv i)) :=
  (cubicModel F).homogeneousValue_eq a x v _ ha (cubicTest a x v ha hF hx hv)
    (homogeneous_cubic hf e) (cubic_sum e) hα

end NcCubic.Paper.Log.Sections
