/- The generic rank is the actual rank on the hypersurface.
Each locally closed stratum is open dense in exactly one component. -/
module
public import NcCubic.PaperStackRelativeProjected
public import NcCubic.PaperRelativeRank

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Supports
open AlgebraicGeometry StackQuotient Relative
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

theorem dense_open (h3 : 3 ≤ N) (i : Index N) :
    let T := (s.stackComponents h3 i).val
    IsOpen ((Subtype.val : T → _) ⁻¹' s.stackStratum i) ∧
    Dense ((Subtype.val : T → _) ⁻¹' s.stackStratum i) := by
  obtain ⟨hl,hi,-,he⟩ := s.stratum h3 i
  rw [← he]
  have ho := hl.isOpen_preimage_val_closure
  have := Subtype.preirreducibleSpace hi.closure.isPreirreducible
  obtain ⟨x,hx⟩ := hi.nonempty
  exact ⟨ho,ho.dense ⟨⟨x,subset_closure hx⟩,hx⟩⟩

theorem inclusion_iff (h3 : 3 ≤ N) (i j : Index N) :
    closure (s.stackStratum i) ⊆ closure (s.stackStratum j) ↔ i = j := by
  rw [(s.stratum h3 i).2.2.2,(s.stratum h3 j).2.2.2]
  refine ⟨fun h => (s.stackComponents h3).injective (Subtype.ext ?_),?_⟩
  · exact Set.Subset.antisymm h
      ((s.stackComponents h3 i).property.2 (s.stackComponents h3 j).property.1 h)
  · rintro rfl
    exact Set.Subset.rfl

open MvPolynomial CategoryTheory Geometry JacobiEquations
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (h : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (a : Supports C (Nat.succ_pos n))
local notation "g" => ι ≫ projToSpecCoeff ℂ n
local notation "realize" => hypersurfaceExteriorBivectorEquiv ι h F hne hF hi

theorem rank_iff (P : Exterior (n+1) ℂ) (i : Relative.Index (n+1)) :
    (∃ x : total (n+1), x.val = point F P ∧
      a.project x ∈ a.stackStratum i) ↔ P ≠ 0 ∧
      BivectorSatisfiesJacobi g (realize P) ∧ Generic.Rank ι F hF hi (realize P) (2 * count i) := by
  rw [← point_stratum_iff_rank ι h F hne hF hi P i, ← image_piece i,
    ← a.project_preimage (by omega) i]
  exact ⟨by rintro ⟨x,hx,h'⟩; exact ⟨x,h',hx⟩,by rintro ⟨x,h',hx⟩; exact ⟨x,hx,h'⟩⟩

end NcCubic.Paper.RelativePGL.Supports
