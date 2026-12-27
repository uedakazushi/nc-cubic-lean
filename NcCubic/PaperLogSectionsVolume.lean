/- The exterior-power identities with the genuine global sections
as their right-hand sides. The normal vector on the cubic need not
be chosen in any particular normalization. -/
module
public import NcCubic.PaperLogSectionsOrder
public import NcCubic.PaperLogSectionsNonzero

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

open JacobianBlocks Fibres
variable {I : Type} [Fintype I] [DecidableEq I]
    {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hf : ∀ j, (f j).IsHomogeneous 3) (hF : F.IsHomogeneous 3)
    (s : Fin p ≃ I)

structure AmbientForm (F : Poly (k+1) m) (hf : ∀ j, (f j).IsHomogeneous 3)
    (s : Fin p ≃ I) (e : Unit ⊕ I ≃ Base (k+1) m)
    (β : Γ(ambientSheaf (k+1) m p,⊤)) : Prop where
  coefficients : AmbientCoefficients hf (order s e) β
  nonzero : β ≠ 0
  evaluation : ∀ a (x : Space (k+1) m) (ha : x a ≠ 0) (v : I → Space (k+1) m),
    ambientEval β a x ha (v ∘ s) = quotientForm (system f ∘ e) x
      (fun i => (ℂ ∙ x).mkQ (v i))
  power : ∀ a (x : Space (k+1) m) (ha : x a ≠ 0) (v : I → Space (k+1) m) (L : Lift x),
    Function.RightInverse L (ℂ ∙ x).mkQ →
    contractVolume (cons x v ∘ e.symm)
      (ExteriorAlgebra.map L ((bivector (ambientPair F x))^(k+1))) =
      ((k+1).factorial : ℂ) * ambientEval β a x ha (v ∘ s)

structure CubicForm (hF : F.IsHomogeneous 3) (hf : ∀ j, (f j).IsHomogeneous 3)
    (s : Fin p ≃ I) (e : Unit ⊕ I ≃ Base k m)
    (α : Γ(cubicSheaf F p,⊤)) : Prop where
  coefficients : CubicCoefficients hf F (order s e) α
  nonzero : α ≠ 0
  evaluation : ∀ a (x : Space (k+1) m) (ha : x a ≠ 0) (hx : eval x F = 0)
    (v : I → Space (k+1) m) (hv : ∀ i, differential F x (v i) = 0),
    cubicEval hF α a x ha hx (v ∘ s) (fun j => hv (s j)) =
      onCubic F (quotientForm (truncated f ∘ e)) x (fun i => tangentClass F x (v i) (hv i))
  power : ∀ a (x : Space (k+1) m) (ha : x a ≠ 0) (hx : eval x F = 0)
    (v : I → Space (k+1) m) (hv : ∀ i, differential F x (v i) = 0)
    (z : Space (k+1) m) (L : Lift x), Function.RightInverse L (ℂ ∙ x).mkQ →
    contractVolume (appendNormal (cons x v ∘ e.symm) z) (ExteriorAlgebra.map L
      (ExteriorAlgebra.map (tangent F x).subtype ((bivector (restrictedPair F x))^(k+1)))) =
      ((k+1).factorial : ℂ) * cubicEval hF α a x ha hx (v ∘ s) (fun j => hv (s j)) *
        differential F x z

variable {n : ℕ} (hsum : F = ∑ j, part f j) (hi : FirstIntegrals n F f hf)

include hsum hi in
theorem ambient_unique (e : Unit ⊕ I ≃ Base (k+1) m) :
    ∃! β : Γ(ambientSheaf (k+1) m p,⊤), AmbientForm F hf s e β := by
  obtain ⟨β,hβ,h⟩ := ambient_section hf (order s e)
  refine ⟨β,⟨hβ,ambient_nonzero hf hsum hi _ hβ,ambient_value_order s hf e hβ,?_⟩,
    fun β' hβ' => h β' hβ'.coefficients⟩
  intro a x ha v L hL
  rw [ambient_value_order s hf e hβ]
  exact projective_volume hsum e x v L hL

include hsum hi in
theorem cubic_unique (e : Unit ⊕ I ≃ Base k m) :
    ∃! α : Γ(cubicSheaf F p,⊤), CubicForm hF hf s e α := by
  obtain ⟨α,hα,h⟩ := cubic_section hf F (order s e)
  refine ⟨α,⟨hα,cubic_nonzero hf hsum hi hF _ hα,cubic_value_order s hf hF e hα,?_⟩,
    fun α' hα' => h α' hα'.coefficients⟩
  intro a x ha hx v hv z L hL
  rw [cubic_value_order s hf hF e hα _ _ _ _ v hv]
  exact cubic_volume hsum hF e x hx v hv z L hL

end NcCubic.Paper.Log.Sections
