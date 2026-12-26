/- A-v66, prop:pg-log. The number of blocks is written k+1 so that
the omitted final block is specified even when there is just one. -/
module
public import NcCubic.PaperLogFormula
public import NcCubic.PaperLogRestriction
public import NcCubic.PaperZeroBlock
public import NcCubic.NormalData

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
open BlockRank JacobianBlocks MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Log
variable {k m : ℕ}

/-- Exterior-power and logarithmic identities on the cone, the ambient
projective space and the projective cubic. Twisted sections are described
on the standard atlas by polynomial coefficients, quotient tangents and
their actual overlap maps. Reindexing is simultaneous in rows and columns,
fixing the volume convention. -/
structure Display (F : Poly (k+1) m) (f : Potentials (k+1) m) : Prop where
  scalar : ((k+1).factorial : ℂ) ≠ 0
  cone : ∀ x g h, eval x (blockBracket f g h) =
    differential h x (pairSharp (blockPair m (grad F x)) (differential g x))
  ambientSharp_eq : ∀ x φ, ambientSharp F x φ = pairSharp (ambientPair F x) φ
  restrictedSharp_eq : ∀ x φ, restrictedSharp F x φ = pairSharp (restrictedPair F x) φ
  affine : ∀ x v, contractVolume v ((blockTensor m (grad F x))^(k+1)) =
    ((k+1).factorial : ℂ) * dWedge (system f) x v
  lifts : ∀ x : Space (k+1) m, ∃ L : Lift x, Function.RightInverse L (ℂ ∙ x).mkQ
  ambientSlots : Nonempty (Unit ⊕ Fin (m+k) ≃ Base (k+1) m)
  ambient : ∀ (I : Type) [Fintype I] [DecidableEq I] (e : Unit ⊕ I ≃ Base (k+1) m),
    Twisted (3*(k+1)+m) (quotientForm (system f ∘ e)) ∧
    ∀ x (v : I → Space (k+1) m) (L : Lift x), Function.RightInverse L (ℂ ∙ x).mkQ →
      contractVolume (cons x v ∘ e.symm)
        (ExteriorAlgebra.map L ((bivector (ambientPair F x))^(k+1))) =
        ((k+1).factorial : ℂ) * quotientForm (system f ∘ e) x
          (fun i => (ℂ ∙ x).mkQ (v i))
  logs : Logarithmic f
  normal : ∀ x, x ≠ 0 → ∃ z, differential F x z = 1
  transition : ∀ x, eval x F = 0 → ∀ j v, differential F (normalize j x) (changeTangent j x v) =
    ((x j)⁻¹)^3 * differential F x v
  cubicSlots : Nonempty (Unit ⊕ Fin (m+k-1) ≃ Base k m)
  cubic : ∀ (I : Type) [Fintype I] [DecidableEq I] (e : Unit ⊕ I ≃ Base k m),
    Twisted (3*(k+1)+m-3) (quotientForm (truncated f ∘ e)) ∧
    ∀ x, eval x F = 0 → ∀ (v : I → Space (k+1) m) (hv : ∀ i, differential F x (v i) = 0)
      (z : Space (k+1) m) (L : Lift x), Function.RightInverse L (ℂ ∙ x).mkQ →
      contractVolume (appendNormal (cons x v ∘ e.symm) z) (ExteriorAlgebra.map L
        (ExteriorAlgebra.map (tangent F x).subtype ((bivector (restrictedPair F x))^(k+1)))) =
        ((k+1).factorial : ℂ) * onCubic F (quotientForm (truncated f ∘ e)) x
          (fun i => tangentClass F x (v i) (hv i)) * differential F x z

theorem display {F : Poly (k+1) m} {f : Potentials (k+1) m} (hN : 5 ≤ 3*(k+1)+m)
    (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : F = ∑ s, part f s)
    (hi : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) : Display F f := by
  have hF : F.IsHomogeneous 3 := hsum.symm ▸ PlaneGradient.total_homogeneous f hf
  refine ⟨by exact_mod_cast Nat.factorial_ne_zero (k+1), ?_, ambientSharp_pairSharp F,
    restrictedSharp_pairSharp F,volume_identity hsum,exists_lift,
    ⟨Fintype.equivOfCardEq ?_⟩, ?_, logarithmic hf,normal_exists hi,normal_transition hF,
    ⟨Fintype.equivOfCardEq ?_⟩, ?_⟩
  · intro x g h
    rw [eval_blockBracket hsum,sharp_eq_pairs]
    rfl
  · simp [Base]; omega
  · intro I _ _ e
    exact ⟨twisted_system hf e,projective_volume hsum e⟩
  · simp [Base]; omega
  · intro I _ _ e
    exact ⟨twisted_truncated hf e,cubic_volume hsum hF e⟩

end Log

/-- The actual polynomial bracket is transported by the displayed basis.
No smoothness condition on the individual plane cubics is needed. -/
def LogStatement : Prop :=
  ∀ (n k m : ℕ), 5 ≤ n+2 → n+2 = 3*(k+1)+m →
  ∀ (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m), (∀ s, (f s).IsHomogeneous 3) → HasBlockTrivector P b →
      polynomialInBasis F b = ∑ s, part f s →
    (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g h) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis h b)) ∧
    Log.Display (polynomialInBasis F b) f

theorem log : LogStatement := by
  intro n k m hN he F hF hne hs P b f hf hP hsum
  exact ⟨normalForm_bracket_covariance F P b f hP hsum,
    Log.display (he ▸ hN) hf hsum ((PlaneGradient.isolated_in_basis_iff F b).mpr
      ((smooth_iff_isolated_gradient F hF hne).mp hs))⟩

end NcCubic.Paper
