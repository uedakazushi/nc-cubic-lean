/- Equality of scheme automorphisms is detected on the homogeneous
coordinates of complex points. -/
module
public import NcCubic.PaperLinearActionInterface
public import NcCubic.PaperLinearActionClosed
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ)

theorem smooth (hN : 2 ≤ n+1) : Smooth (structureMap F) := by
  cases n with
  | zero => omega
  | succ m =>
    apply (CanonicalHypersurface.smooth_iff_isolated_gradient F.form F.homogeneous
      (F.form_ne (by omega))).mpr
    exact (smooth_iff_isolated _).mp F.smooth

theorem reduced (hN : 2 ≤ n+1) : IsReduced F.hypersurface := by
  have : Smooth (structureMap F) := smooth F hN
  have : IsNormal F.hypersurface := isNormal_of_isRegular _ (isRegular_of_smooth_over_field
    (structureMap F))
  infer_instance

theorem separated : IsSeparated (structureMap F) := by
  unfold structureMap Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  infer_instance

theorem hom_ext (hN : 2 ≤ n+1) (f g : F.hypersurface ⟶ F.hypersurface)
    (hf : f ≫ structureMap F = structureMap F) (hg : g ≫ structureMap F = structureMap F)
    (h : ∀ (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (he : eval x F.form = 0),
      f (point F x hx he) = g (point F x hx he)) : f = g := by
  have : Smooth (structureMap F) := smooth F hN
  have : IsReduced F.hypersurface := reduced F hN
  have : IsSeparated (structureMap F) := separated F
  have : LocallyOfFiniteType (f ≫ structureMap F) := by rw [hf]; infer_instance
  apply ext_of_apply_eq (structureMap F) Set.univ isClosed_univ.isLocallyClosed dense_univ _
    (hf.trans hg.symm)
  intro p _ hp
  obtain ⟨x,hx,he,rfl⟩ := closed_point F p hp
  exact h x hx he

theorem aut_ext (hN : 2 ≤ n+1) {φ ψ : Aut (over F)}
    (h : ∀ (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (he : eval x F.form = 0),
      φ.asIso.hom.left (point F x hx he) = ψ.asIso.hom.left (point F x hx he)) : φ = ψ := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact hom_ext F hN _ _ (Over.w _) (Over.w _) h

end NcCubic.Paper.LinearAction
