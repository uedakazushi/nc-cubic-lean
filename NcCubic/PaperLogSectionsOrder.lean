/- Comparison with an arbitrarily indexed tuple in the logarithmic
and volume formulas. The order chosen for the factors indexes the
vectors as well, so there is no implicit orientation sign. -/
module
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

variable {I J : Type} (s : Fin p ≃ I) (e : Unit ⊕ I ≃ J)

def order : Unit ⊕ Fin p ≃ J :=
  (Equiv.sumCongr (Equiv.refl Unit) s).trans e

variable [Fintype I] [DecidableEq I]

theorem contracted_order (g : J → Poly k m) (x : Space k m) (v : I → Space k m) :
    contracted (g ∘ order s e) x (v ∘ s) = contracted (g ∘ e) x v := by
  let r := Equiv.sumCongr (Equiv.refl Unit) s
  change dWedge ((g ∘ e) ∘ r) x (cons x (v ∘ s)) = dWedge (g ∘ e) x (cons x v)
  rw [dWedge_reindex]
  apply congrArg (dWedge _ x)
  funext j
  obtain ⟨i,rfl⟩ := r.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  cases i <;> rfl

variable {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hf : ∀ j, (f j).IsHomogeneous 3) (hF : F.IsHomogeneous 3)

theorem ambient_value_order (e : Unit ⊕ I ≃ Base (k+1) m)
    {β : Γ(ambientSheaf (k+1) m p,⊤)} (hβ : AmbientCoefficients hf (order s e) β)
    (a : BlockIndex (k+1) m) (x : Space (k+1) m) (ha : x a ≠ 0) (v : I → Space (k+1) m) :
    ambientEval β a x ha (v ∘ s) =
      quotientForm (system f ∘ e) x (fun i => (ℂ ∙ x).mkQ (v i)) := by
  rw [ambient_value hf _ hβ,quotientForm_apply,quotientForm_apply,contracted_order]

theorem cubic_value_order (e : Unit ⊕ I ≃ Base k m)
    {α : Γ(cubicSheaf F p,⊤)} (hα : CubicCoefficients hf F (order s e) α)
    (a : BlockIndex (k+1) m) (x : Space (k+1) m) (ha : x a ≠ 0) (hx : eval x F = 0)
    (v : I → Space (k+1) m) (hv : ∀ i, differential F x (v i) = 0) :
    cubicEval hF α a x ha hx (v ∘ s) (fun j => hv (s j)) =
      onCubic F (quotientForm (truncated f ∘ e)) x (fun i => tangentClass F x (v i) (hv i)) := by
  rw [cubic_value hf hF _ hα,onCubic_apply,onCubic_apply,contracted_order]

end NcCubic.Paper.Log.Sections
