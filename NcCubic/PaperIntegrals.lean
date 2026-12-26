/- A-v66, prop:pg-first-integrals. Analytic symplectic leaves in the
ambient projective space and on the cubic. -/
module
public import NcCubic.PaperFibres
public import NcCubic.PaperIntegralsLeaf

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
open BlockRank JacobianBlocks MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Integrals
open Fibres Module
variable {k m n : ℕ}

/-- In fact every connected component in the maximal-rank part of
*any* fibre is a complex-analytic symplectic leaf. The smoothness of that
part is proved pointwise by the charts, including at an active pivot with
all passive coordinates zero. The hypothesis 5 ≤ n+2 ensures a nonempty
restricted base even when the passive coordinates are absent. -/
structure Leaves (n : ℕ) {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) : Prop where
  integrals : FirstIntegrals n F f hf
  ordinary : m = 0 → 0 < k ∧ finrank ℂ (Values k 0) = k ∧
    Nonempty (WeightedSpace k m ≃ Projectivization ℂ (Values k 0))
  ambient : ∀ (b : WeightedSpace (k+1) m) (p : Point (k+1) m), p ∈ ambientFibre F f hf b →
    SymplecticLeaf F f (connectedComponentIn (ambientFibre F f hf b) p)
  fibreEquality : ∀ b, cubicFibre F f hf b = ambientFibre F f hf (embedBase k m b)
  cubic : ∀ (b : WeightedSpace k m) (p : Point (k+1) m), p ∈ cubicFibre F f hf b →
    CubicLeaf hsum (connectedComponentIn (cubicFibre F f hf b) p)

theorem leaves {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1)+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3)
    (hi : FirstIntegrals n F f hf) : Leaves n hsum hf := by
  refine ⟨hi,?_,ambient_leaf hsum hf hF (Nat.succ_pos _),
    cubicFibre_eq hsum hf,cubic_leaf hsum hf hF⟩
  intro hm
  exact ⟨by omega,by simp [Values,Log.Base],hi.ordinary hm⟩

end Integrals

def IntegralsStatement : Prop :=
  ∀ (n k m : ℕ), 5 ≤ n+2 → n+2 = 3*(k+1)+m →
  ∀ (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3), HasBlockTrivector P b →
    ∀ hsum : polynomialInBasis F b = ∑ s, part f s,
    (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g h) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis h b)) ∧
    Integrals.Leaves n hsum hf

theorem integrals : IntegralsStatement := by
  intro n k m hN he F hF hne hs P b f hf hP hsum
  obtain ⟨hcov,hi⟩ := fibres n k m hN he F hF hne hs P b f hf hP hsum
  exact ⟨hcov,Integrals.leaves hN he hf hsum (BlockHessian.homogeneous_in_basis hF b) hi⟩

end NcCubic.Paper
