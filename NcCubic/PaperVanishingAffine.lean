/- The comparison required for the evaluation on affine opens is the
composition of the exterior-power and Kähler comparisons. -/
module

public import NcCubic.PaperVanishingComparison
public import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpenWedge
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AffineExteriorPower
open Geometry (affineCotangentSectionsEquiv affineCotangentSectionsEquiv_d)
open Variety (coeff)

set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (p : ℕ)
    (U : X.Opens) (hU : IsAffineOpen U)

def exteriorSections : Γ(differentialForms f p,U) ≃ₗ[Γ(X,U)]
    ⋀[Γ(X,U)]^p Γ(Scheme.Hom.relativeDifferentials f,U) := by
  let : (Scheme.Hom.relativeDifferentials f).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials f
  exact (affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials f) hU
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) p).toLinearEquiv

theorem exteriorSections_basic (s : Fin p → Γ(X,U)) :
    exteriorSections f p U hU (basicForm f p s) =
      exteriorPower.ιMulti Γ(X,U) p (fun i =>
        (Scheme.Hom.universalRelativeDerivation f).d (X := op U) (s i)) := by
  let : (Scheme.Hom.relativeDifferentials f).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials f
  exact affineOpenExteriorPowerΓIso_hom_homogeneousProd
    (Scheme.Hom.relativeDifferentials f) hU
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) p
    (fun i => (Scheme.Hom.universalRelativeDerivation f).d (X := op U) (s i))

def affineComparison : Comparison f p where
  equiv U hU := (exteriorSections f p U hU).trans
    (exteriorPowerCongr (affineCotangentSectionsEquiv f U hU) p)
  basic U hU s := by
    rw [LinearEquiv.trans_apply,exteriorSections_basic,
      exteriorPowerCongr_apply]
    erw [exteriorPower.map_apply_ιMulti]
    apply congrArg (exteriorPower.ιMulti Γ(X,U) p)
    funext i
    exact affineCotangentSectionsEquiv_d f U hU (s i)

end NcCubic.Paper.LowTwist
