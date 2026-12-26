/- On a smooth scheme, a bivector is detected by the values of its
brackets on functions of an affine open cover. -/
module
public import NcCubic.Geometry.ProjectiveBiderivationExt
public import NcCubic.Geometry.BivectorFaithfulnessCanonical
public import NcCubic.Geometry.CanonicalImmersionBracket
public import NcCubic.Geometry.BivectorLinearity
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open AlgebraicGeometry CategoryTheory Geometry
open Stacks.AlgebraicGeometry.ReflexiveModules
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth f]
    {ι : Type} (W : ι → X.Opens)

set_option maxHeartbeats 1000000 in
theorem faithful (hW : ∀ i, IsAffineOpen (W i)) (hc : iSup W = ⊤) (π : AlgebraicBivector f)
    (h : ∀ i (a b : Γ(X,W i)), (algebraicBivectorBiderivation f π).bracket (W i) a b = 0) :
    π = 0 := by
  let : (Scheme.Hom.relativeDifferentials f).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials f
  let : (tangentSheaf f).IsFinitePresentation :=
    PullbackDual.isFinitePresentation_of_isFiniteLocallyFree _
      (isFiniteLocallyFree_dualSheaf _ (Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f))
  apply algebraicBivectorBracket_ext_smooth f
  apply relative_biderivation_ext_of_affine_cover f W hW hc
    (algebraicBivectorBiderivation f π) (algebraicBivectorBiderivation f 0)
    (algebraicBivectorBiderivation_isRelative f π) (algebraicBivectorBiderivation_isRelative f 0)
  exact fun i a b => (h i a b).trans (algebraicBivectorBracket_zero f _ a b).symm

end NcCubic.Paper.Adjunction
