/- The equations and differential of the global Schouten map, in any
linear coordinates realizing the gradient contractions. -/
module

public import NcCubic.PaperNonellipticMixed
public import NcCubic.Geometry.GeometricRepresentationEquiv
public import NcCubic.Geometry.CanonicalImmersionBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Geometry AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {Z : Scheme} (g : Z ⟶ Spec (CommRingCat.of ℂ))

/-- Evaluate the Schouten operation on all opens of the scheme. -/
def bivectorSchouten (π τ : bivectorCoefficientSections g) : triderivations g :=
  sheafSchouten g (algebraicBivectorBiderivation g π) (algebraicBivectorBiderivation g τ)
    (algebraicBivectorBiderivation_isRelative g π) (algebraicBivectorBiderivation_isRelative g τ)

/-- All scalar coordinates of the self-bracket, in the given linear parametrization. -/
def bivectorIdeal {N : ℕ} (e : Trivector N ≃ₗ[ℂ] bivectorCoefficientSections g) :
    Ideal (JacobiEquations.Parameters N ℂ) :=
  scalarIdeal fun x : Points N => bivectorSchouten g (e (parameter x)) (e (parameter x))

def compatible (π τ : bivectorCoefficientSections g) : Prop :=
  Schouten.onOpens (algebraicBivectorBiderivation g π) (algebraicBivectorBiderivation g τ) = 0

theorem compatible_self (π : bivectorCoefficientSections g) :
    compatible g π π ↔ BivectorSatisfiesJacobi g π :=
  Schouten.self_onOpens_eq_zero_iff (algebraicBivectorBiderivation g π) g

variable {n : ℕ} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})
local notation "f" => ι ≫ projToSpecCoeff ℂ n

theorem bivectorIdeal_eq (hN : 5 ≤ n+1) (hG0 : G ≠ 0) (hiso : HasIsolatedGradientZero G)
    (e : Trivector (n+1) ≃ₗ[ℂ] bivectorCoefficientSections f)
    (h : ∀ P, HasStandardRepresentative ι G hG hideal (e P) P) :
    bivectorIdeal f e = JacobiEquations.universalIdeal G :=
  sheafIdeal_eq ι G hG hideal hN hG0 hiso
    (fun x => algebraicBivectorBiderivation f (e (parameter x)))
    (fun x => algebraicBivectorBiderivation_isRelative f (e (parameter x)))
    (fun x => h (parameter x))

theorem compatible_iff (hN : 5 ≤ n+1) (hG0 : G ≠ 0) (hiso : HasIsolatedGradientZero G)
    (P Q : Trivector (n+1)) (π τ : bivectorCoefficientSections f)
    (hP : HasStandardRepresentative ι G hG hideal π P)
    (hQ : HasStandardRepresentative ι G hG hideal τ Q) :
    compatible f π τ ↔ Schouten.coefficients (contractionCoefficients G P)
      (contractionCoefficients G Q) = 0 :=
  mixed_iff ι G hG hideal hN hG0 hiso P Q (algebraicBivectorBiderivation f π)
    (algebraicBivectorBiderivation f τ) (algebraicBivectorBiderivation_isRelative f π)
    (algebraicBivectorBiderivation_isRelative f τ) hP hQ

end NcCubic.Paper.JacobiRestriction
