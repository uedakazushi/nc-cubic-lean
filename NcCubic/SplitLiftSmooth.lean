/- Transport smoothness across the closed presentation of the cubic fourfold. -/
module
public import NcCubic.SplitLiftForms
public import NcCubic.PaperEllipticDivisor

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open MvPolynomial CategoryTheory AlgebraicGeometry Geometry.CanonicalHypersurface
open ProjectiveSpectrum.Proj (projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span)
open Lifting (P Xeq projection)
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000

theorem smooth_ker {n : ℕ} {Z : Scheme.{0}} (i : Z ⟶ P n) [IsClosedImmersion i]
    (h : Smooth (i ≫ Lifting.base n)) : Smooth (projection i.ker) := by
  obtain ⟨e,he⟩ := Split.closed_iso i i.ker rfl
  have hh : projection i.ker = e.inv ≫ i ≫ Lifting.base n := by
    rw [Iso.eq_inv_comp,projection,← Category.assoc,he]
  rw [hh]
  infer_instance

variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

theorem smooth : Smooth (projection (Xeq (F e hg))) := by
  let p := sum e hg
  have hp : p.val.IsHomogeneous 3 := p.property
  let i := embedding p.val hp
  have hi : i.ker = Xeq (F e hg) :=
    projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span ℂ 6 i p
      (idealOfClosedSubscheme_embedding _ hp 0 1 Fin.zero_ne_one)
  rw [← hi]
  exact smooth_ker i ((smooth_iff_isolated_gradient (n := 4) _ hp (neq e hg)).mpr (isolated e hg))

end NcCubic.Paper.SplitLift
