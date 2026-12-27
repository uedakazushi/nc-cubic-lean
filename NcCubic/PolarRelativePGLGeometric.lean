/- The stabilizer calculation at arbitrary geometric points of
the PGL presentation. The field need not be algebraically closed. -/
module
public import NcCubic.PolarRelativeIsotropyMap
public import NcCubic.PolarRelativePGL
public import NcCubic.PaperRelativePGLUnramified
public import NcCubic.PaperRelativePGLFinite

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false

open Stacks.Groupoids
attribute [local instance] autGrp ptGrp
namespace Projective

variable {N : ℕ} [NeZero N] (hN : 0 < N) {K : Type} [Field K] [Algebra ℂ K]

local instance : Subsingleton (affine K).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))

local instance : IsIntegral (affine K).left :=
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of K)))
local instance : IsLocallyArtinian (affine K).left :=
  inferInstanceAs (IsLocallyArtinian (Spec (CommRingCat.of K)))

abbrev cubicStabilizer (x : affine K ⟶ Cubics N) :=
  Geometric.projection (T := affine K) (projectiveAction hN).groupoid x

abbrev pairStabilizer (x : affine K ⟶ Pairs N) :=
  Geometric.projection (T := affine K) (projectivePairAction hN).groupoid x

theorem cubic_geometric (x : affine K ⟶ Cubics N) :
    IsFinite (cubicStabilizer hN x).left ∧ Etale (cubicStabilizer hN x).left :=
  Geometric.finite_etale (T := affine K) (projectiveAction hN).groupoid x
    (RelativePGL.arrows_finite (projectiveAction hN) (cubics_finite hN))
    (RelativePGL.cubic_unramified hN)

theorem pair_geometric (x : affine K ⟶ Pairs N) :
    IsFinite (pairStabilizer hN x).left ∧ Etale (pairStabilizer hN x).left :=
  Geometric.finite_etale (T := affine K) (projectivePairAction hN).groupoid x
    (RelativePGL.arrows_finite (projectivePairAction hN) (pairs_finite hN))
    (RelativePGL.pair_unramified hN)

theorem geometric_closed (x : affine K ⟶ Pairs N) :
    IsClosedImmersion (Geometric.map (G := (projectivePairAction hN).groupoid)
      x (forgetProjective hN).hom).left :=
  Geometric.closed (G := (projectivePairAction hN).groupoid) x (forgetProjective hN).hom
    (same_pullback (forgetProjective hN) rfl)
    (pair_geometric hN x).1 (cubic_geometric hN (x ≫ forgetPairs N)).1

end Projective
end NcCubic.Paper.RelativeFibre
