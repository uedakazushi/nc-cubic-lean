/- The second Euler contraction in the logarithmic display is the
restriction of a global form on projective space. The latter is
constructed from the truncated list of first integrals. -/
module
public import NcCubic.PaperLogSectionsPullComparison
public import NcCubic.PaperLogSectionsVolume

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

variable {I : Type} [Fintype I] [DecidableEq I]
    {F : Poly (k+1) m} {f : Potentials (k+1) m}
    {hF : F.IsHomogeneous 3} {hf : ∀ j, (f j).IsHomogeneous 3}
    {s : Fin p ≃ I} {e : Unit ⊕ I ≃ Base k m}

abbrev truncatedSheaf (k m p : ℕ) : (ambient (k+1) m).Modules :=
  tensor (differentialForms (ambientToCoeff (k+1) m) p)
    (twistingSheaf (homogeneousSubmodule (BlockIndex (k+1) m) ℂ)
      ((3*(k+1)+m-3 : ℕ) : ℤ))

def truncatedEval (τ : Γ(truncatedSheaf k m p,⊤)) (a : BlockIndex (k+1) m)
    (x : Space (k+1) m) (ha : x a ≠ 0) (v : Fin p → Space (k+1) m) : ℂ :=
  (ambientModel (k+1) m).homogeneousValue a x v (3*(k+1)+m-3) (ambientTest a x v ha) τ

structure TruncatedLift (hf : ∀ j, (f j).IsHomogeneous 3) (s : Fin p ≃ I)
    (e : Unit ⊕ I ≃ Base k m) (α : Γ(cubicSheaf F p,⊤))
    (τ : Γ(truncatedSheaf k m p,⊤)) : Prop where
  coefficients : (ambientModel (k+1) m).Represents
    (homogeneous_cubic hf (order s e)) (3*(k+1)+m-3) τ
  nonzero : τ ≠ 0
  evaluation : ∀ a (x : Space (k+1) m) (ha : x a ≠ 0) (v : I → Space (k+1) m),
    truncatedEval τ a x ha (v ∘ s) = quotientForm (truncated f ∘ e) x
      (fun j => (ℂ ∙ x).mkQ (v j))
  restriction : Pullback.pull F p (3*(k+1)+m-3) τ = α

theorem CubicForm.truncated_lift {α : Γ(cubicSheaf F p,⊤)} (hα : CubicForm hF hf s e α) :
    ∃! τ : Γ(truncatedSheaf k m p,⊤), TruncatedLift hf s e α τ := by
  obtain ⟨τ,hτ,hu⟩ := (ambientModel (k+1) m).existsUnique
    (homogeneous_cubic hf (order s e)) _ (cubic_sum (order s e))
  have hp := Pullback.pull_eq F _ (homogeneous_cubic hf (order s e))
    (cubic_sum (order s e)) hτ hα.coefficients
  refine ⟨τ,⟨hτ,?_,?_,hp⟩,fun τ' hτ' => hu τ' hτ'.coefficients⟩
  · intro hz
    apply hα.nonzero
    rw [← hp,hz,map_zero]
  · intro a x ha v
    refine ((ambientModel (k+1) m).homogeneousValue_eq a x (v ∘ s) _ ha
      (ambientTest a x _ ha) (homogeneous_cubic hf (order s e)) (cubic_sum (order s e)) hτ).trans ?_
    rw [quotientForm_apply,quotientForm_apply,contracted_order]

end NcCubic.Paper.Log.Sections
