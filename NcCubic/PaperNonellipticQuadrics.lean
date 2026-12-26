/- All scalar coordinates on the geometric target are represented by
unique homogeneous quadrics, including coordinates not coming from a
particular finite list of local chart tests. -/
module

public import NcCubic.PaperNonellipticBivectorComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Geometry JacobiEquations AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

theorem diagonal_form {N : ℕ} (F : CubicPolynomial N) (hF : F.IsHomogeneous 3)
    (φ : space F →ₗ[ℂ] ℂ) :
    ∃ p : Parameters N ℂ, p.IsHomogeneous 2 ∧ ∀ x : Points N, x p = φ (diagonal F hF x) := by
  classical
  let : Fintype {d : Fin N →₀ ℕ // d.degree = 3} :=
    (Finsupp.finite_of_degree_eq (σ := Fin N) 3).fintype
  let ψ := φ.comp (coordinates F).leftInverse
  refine ⟨∑ t : CubicIndex N, C (ψ (Pi.single t 1)) * equationPolynomial F (fullIndex t), ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro t _
    apply IsHomogeneous.C_mul
    exact equation_quadratic F (universal N ℂ) universal_linear (fullIndex t)
  · intro x
    have he : φ (diagonal F hF x) = ψ (coordinates F (diagonal F hF x)) := by
      dsimp only [ψ, LinearMap.comp_apply]
      rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (coordinates_injective F))]
    rw [he, ← (Pi.basisFun ℂ (CubicIndex N)).sum_repr (coordinates F (diagonal F hF x)),
      map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hc (a : ℂ) : x (C a) = a := x.commutes a
    rw [map_mul, hc, equationPolynomial_eval F hF, map_smul, Pi.basisFun_apply,
      Pi.basisFun_repr, smul_eq_mul, mul_comm]
    rfl

variable {Z : Scheme} (g : Z ⟶ Spec (CommRingCat.of ℂ))

def Quadratic {N : ℕ} (e : Trivector N ≃ₗ[ℂ] bivectorCoefficientSections g) : Prop :=
  ∀ φ : triderivations g →ₗ[ℂ] ℂ, ∃! p : Parameters N ℂ,
    p.IsHomogeneous 2 ∧ ∀ x : Points N,
      x p = φ (bivectorSchouten g (e (parameter x)) (e (parameter x)))

variable {n : ℕ} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})
local notation "f" => ι ≫ projToSpecCoeff ℂ n

theorem quadratic (e : Trivector (n+1) ≃ₗ[ℂ] bivectorCoefficientSections f)
    (h : ∀ P, HasStandardRepresentative ι G hG hideal (e P) P) :
    Quadratic f e := by
  intro φ
  let T := testCharts ι G hG hideal
  let ψ := (φ.comp T.leftInverse).comp (toCharts G)
  obtain ⟨p,hp,hp'⟩ := diagonal_form G hG ψ
  have ht (x : Points (n+1)) :
      x p = φ (bivectorSchouten f (e (parameter x)) (e (parameter x))) := by
    let S := bivectorSchouten f (e (parameter x)) (e (parameter x))
    have hs : T S = toCharts G (diagonal G hG x) := by
      dsimp only [T, S, bivectorSchouten, diagonal]
      rw [testCharts_self, map_add]
      have he := chart_values_standard G hG ι hideal _ _ (h (parameter x))
      exact congrArg₂ (· + ·) he he
    rw [hp']
    change φ (T.leftInverse (toCharts G (diagonal G hG x))) = φ S
    rw [← hs, LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (testCharts_injective ι G hG hideal))]
  refine ⟨p,⟨hp,ht⟩,?_⟩
  rintro q ⟨_,hq⟩
  apply MvPolynomial.funext
  intro v
  exact (hq (aeval v)).trans (ht (aeval v)).symm

end NcCubic.Paper.JacobiRestriction
