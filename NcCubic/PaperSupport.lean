/- A-v66, Proposition pg-deg-support. -/
module

public import NcCubic.PaperSupportProduct
public import NcCubic.PaperSupportCoproduct

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open MvPolynomial AlgebraicGeometry Degeneracy
open BlockRank (Potentials)
open PlaneGradient (total total_homogeneous)
open CriticalCover (SmoothPlanes)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

def parts (A : (space k m).IdealSheafData) (i : Option (Fin k)) := i.elim A (elliptic h)

theorem splits_parts {D A : (space k m).IdealSheafData} (he : D = A ⊓ curves h)
    (hd : ∀ s, A ⊔ elliptic h s = ⊤) : Splits D (parts h A) := by
  apply splits
  · rw [iInf_option]
    exact he
  · rintro (_ | s) (_ | t) hne
    · exact (hne rfl).elim
    · exact hd t
    · exact (sup_comm _ _).trans (hd s)
    · exact disjoint_elliptic h (fun e => hne (congrArg some e))

theorem ambient_splits : Splits (degeneration h 0) (parts h (delta h)) :=
  splits_parts h (deg_zero h) (disjoint_delta h)

theorem restricted_splits :
    Splits (hypersurface h ⊔ degeneration h 0) (parts h (residual h)) :=
  splits_parts h (restricted_zero h) (disjoint_residual h)

/-- The rank conditions are evaluated on arbitrary rings of each affine chart.
The support identities hold at every scheme point. At rank zero the
coproduct isomorphisms commute with the embeddings in projective space. -/
def Data : Prop :=
  (∀ r, r < k →
    Represents (degeneration h r) (ambientZero (total f) (r+1)) ∧
    Represents (hypersurface h ⊔ degeneration h r) (restrictedZero (total f) (r+1)) ∧
    ((degeneration h r).support : Set (space k m)) = rankSupport h r ∧
    ((hypersurface h ⊔ degeneration h r).support : Set (space k m)) =
      ((hypersurface h).support : Set (space k m)) ∩ rankSupport h r) ∧
  degeneration h 0 = delta h ⊓ curves h ∧
  hypersurface h ⊔ degeneration h 0 = residual h ⊓ curves h ∧
  Splits (degeneration h 0) (parts h (delta h)) ∧
  Splits (hypersurface h ⊔ degeneration h 0) (parts h (residual h))

theorem data (hi : Isolated (total f)) : Data h :=
  ⟨fun r _ => ⟨ambient_sheaf (total_homogeneous f h.1) (r+1),
    restricted_sheaf (total_homogeneous f h.1) (r+1) hi,
    support_eq h r,restricted_support_eq h r⟩,
    deg_zero h,restricted_zero h,ambient_splits h,restricted_splits h⟩

end NcCubic.Paper.DegeneracySupport

namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank Geometry.CanonicalHypersurface JacobianBlocks
open CriticalCover (SmoothPlanes)
open PlaneGradient (total)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a smooth hypersurface and any adapted basis, assuming smooth
ternary restrictions, including the case without central coordinates. -/
def SupportStatement : Prop :=
  ∀ (n k m : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials k m) (h : SmoothPlanes f), HasBlockTrivector P b →
      polynomialInBasis F b = total f →
    (∀ g q, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g q) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis q b)) ∧
    DegeneracySupport.Data h

theorem support : SupportStatement := by
  intro n k m F hF hne hs P b f h hP he
  refine ⟨normalForm_bracket_covariance F P b f hP he, DegeneracySupport.data h ?_⟩
  rw [← he]
  exact (PlaneGradient.isolated_in_basis_iff F b).mpr ((smooth_iff_isolated_gradient F hF hne).mp hs)

end NcCubic.Paper
