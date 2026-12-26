/- A-v66, Proposition pg-deg-ideal. -/
module
public import NcCubic.DegeneracySheaf
public import NcCubic.DegeneracyBracket
public import NcCubic.PaperZeroBlock

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank Geometry.CanonicalHypersurface
open Degeneracy JacobianBlocks ExteriorAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Work in any adapted coordinates. The scheme on the hypersurface is
specified by its closed immersion into the same projective space. -/
def DegeneracyConclusion {k m : ℕ} (F : Poly k m) (hF : F.IsHomogeneous 3)
    (f : Potentials k m) : Prop :=
  (∀ s i, partials F s i = pderiv (.inl (s,i)) (part f s)) ∧
  (∀ s, radial (partials F) X s =
      3 * part f s - ∑ a : Fin m, X (.inr a) * pderiv (.inr a) (part f s)) ∧
  (∀ (a : BlockIndex k m) (J : Ideal (sections a)) b c,
    evaluate (chartCovector b) (chartCovector c)
      (map (LinearMap.ker (chartCovector (R := sections a ⧸ J) a)).subtype
        (ambientTensor (test a J) a (test_coord a J) F)) =
      test a J (X a * blockBracket f (X b) (X c) - X b * blockBracket f (X a) (X c) +
        X c * blockBracket f (X a) (X b))) ∧
  (∀ (a : BlockIndex k m) (J : Ideal (sections a)), test a J F = 0 →
    ∃! q, Restriction (test a J) a (test_coord a J) F q) ∧
  ∀ j : ℕ,
    (∀ i, (equation F j i).IsHomogeneous (2*j+1)) ∧
    (∀ D : (space k m).IdealSheafData,
      (Represents D (ambientZero F j) ↔ D = ambientIdeal hF j) ∧
      (Represents D (restrictedZero F j) ↔ D = cubicIdeal hF ⊔ ambientIdeal hF j))

theorem degeneracyConclusion {k m : ℕ} {F : Poly k m} (hF : F.IsHomogeneous 3)
    (hs : Isolated F) {f : Potentials k m} (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ t, part f t) : DegeneracyConclusion F hF f :=
  ⟨partials_eq hsum, radial_euler hf hsum,
    fun a J => ratio_bracket _ hsum a (test_coord a J),
    fun a J => restriction_unique _ hF a (test_coord a J) hs,
    fun j => ⟨equation_degree hF j, ideal_characterization hF j hs⟩⟩

/-- For arbitrary smooth cubics in block form, with no condition on the
plane restrictions. All powers are allowed, in particular 1 ≤ j ≤ k. -/
def IdealStatement : Prop :=
  ∀ (n k m : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials k m), (∀ t, (f t).IsHomogeneous 3) → HasBlockTrivector P b →
      polynomialInBasis F b = ∑ t, part f t →
    (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g h) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis h b)) ∧
    ∃ h : (polynomialInBasis F b).IsHomogeneous 3, DegeneracyConclusion (polynomialInBasis F b) h f

theorem ideal : IdealStatement := by
  intro n k m F hF hne hs P b f hf hP hsum
  have hi : Isolated (polynomialInBasis F b) :=
    (PlaneGradient.isolated_in_basis_iff F b).mpr ((smooth_iff_isolated_gradient F hF hne).mp hs)
  have hh : (polynomialInBasis F b).IsHomogeneous 3 := by
    rw [hsum]
    exact PlaneGradient.total_homogeneous f hf
  exact ⟨normalForm_bracket_covariance F P b f hP hsum,
    hh, degeneracyConclusion hh hi hf hsum⟩

end NcCubic.Paper
