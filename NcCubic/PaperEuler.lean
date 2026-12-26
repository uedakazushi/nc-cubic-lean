/- The ambient Euler quotient and the two vanishings, A-v66, lem:pg-euler. -/
module
public import NcCubic.PaperEulerProjectivization

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite
open Geometry.CotangentCoordinates
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard
attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
set_option Elab.async false

namespace Euler

theorem entry_zero (N : ℕ) (i j : Fin N) : entry (0 : QuadraticFields N) i j = 0 := by
  have h := entry_smul (0 : QuadraticFields N) 0 i j
  simpa using h

/-- A quadratic field disappears precisely when it is the wedge of E with
a linear vector field. The reverse inclusion uses faithfulness of evaluation
on the actual finite locally free cotangent sheaf. -/
theorem projectivize_ker (n : ℕ) :
    (projectivize n).ker = (wedge (n+1)).range := by
  apply Submodule.ext
  intro B
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply (mem_wedge_iff (Nat.succ_pos n) B).mpr
    apply eulerWedge2_eq_zero_of_ambient_zero (entry B) (entry_degree B) (entry_skew B)
    intro U a b
    rw [← projectivize_bracket, h]
    exact algebraicBivectorBracket_zero (X := CanonicalTwistDuality.projective ℂ n) (ambientProjection n) U a b
  · rintro ⟨v,rfl⟩
    rw [← map_zero (projectivize n)]
    let _ := (projectiveCotangent_locallyFreeOfRank n).isFiniteLocallyFree
    apply algebraicBivectorBracket_ext (X := CanonicalTwistDuality.projective ℂ n) (ambientProjection n)
    intro U a b
    rw [projectivize_bracket, projectivize_bracket]
    apply ambientProjectiveBracket_eq_of_eulerWedge _ _ _ _
      (fun i => (vectorCoordinates (n+1) v i).val)
    intro i j
    rw [entry_zero, zero_add, entry_wedge]

set_option backward.isDefEq.respectTransparency false

/-- Keep the additive group fixed when forming a quotient of a tensor product. -/
abbrev bySubmodule {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) := V ⧸ W

/-- The quotient by E ∧ (S₁ ⊗ V), without a chosen complement. -/
def quotientEquiv (n : ℕ) (hn : 3 ≤ n) :
    bySubmodule (V := QuadraticFields (n+1)) (wedge (n+1)).range ≃ₗ[ℂ] Sections n :=
  (Submodule.quotEquivOfEq _ _ (projectivize_ker n).symm).trans
    ((projectivize n).quotKerEquivOfSurjective (projectivize_surjective n hn))

theorem quotientEquiv_mk (n : ℕ) (hn : 3 ≤ n) (B : QuadraticFields (n+1)) :
    quotientEquiv n hn (Submodule.Quotient.mk B) = projectivize n B := by
  rw [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end Euler

/-- Both cohomology groups of the genuine cubic twist vanish. The quotient
isomorphism is required to act by projectivizing the input on every open. -/
def EulerStatement : Prop :=
  ∀ (n : ℕ), 5 ≤ n+1 →
    (∀ d : ℕ, d ≤ 1 →
      IsZero (((Stacks.Cohomology.sectionsFunctor (ProjectiveAmbient n) ⊤).rightDerived d).obj
        ((Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor (polyGrading ℂ n) (-3)).obj
          (bivectorSheaf (ambientProjection n))))) ∧
    ∃ e : Euler.bySubmodule (V := Euler.QuadraticFields (n+1)) (Euler.wedge (n+1)).range ≃ₗ[ℂ] Euler.Sections n,
      ∀ B : Euler.QuadraticFields (n+1), ∀ (U : (ProjectiveAmbient n).Opens)
        (a b : Γ(ProjectiveAmbient n,U)),
        (algebraicBivectorBracket (X := CanonicalTwistDuality.projective ℂ n) (ambientProjection n)
          (e (Submodule.Quotient.mk B))).bracket U a b =
          (ambientProjectiveBracket (Euler.entry B) (Euler.entry_degree B)).bracket U a b

theorem euler : EulerStatement := by
  intro n hN
  have hn : 3 ≤ n := by omega
  constructor
  · intro d _
    exact ProjectiveCohomology.tangentBivector_cubicTwist_raw_acyclic n hn d
  · refine ⟨Euler.quotientEquiv n hn, ?_⟩
    intro B U a b
    rw [Euler.quotientEquiv_mk]
    exact Euler.projectivize_bracket n B U a b

end NcCubic.Paper
