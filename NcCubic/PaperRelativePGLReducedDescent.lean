/- Pulling the restricted quotient back by the uncut atlas gives
the reduced induced subscheme. The same immersion test then descends
to all algebraic spaces representing arbitrary scheme base changes. -/
module
public import NcCubic.PaperRelativePGLReducedQuotients
public import NcCubic.PaperAutStackDescent
public import NcCubic.PaperAutStackModel
public import NcCubic.PaperAutStackSite
public import NcCubic.PolarRelativeAtlas
public import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids AutStack
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : BigFppfSite.{0}}

theorem immersion_yoneda {S : Scheme.{0}} {hS : C.Contains S}
    {U V : BigFppfOver C S hS} (j : U ⟶ V)
    (hj : AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme C S hS).map j)) :
    Space.IsImmersion C S hS (yoneda.map j) :=
  (Space.presheaf_yoneda_map_iff C S hS AlgebraicGeometry.IsImmersion.isStableUnderBaseChange j).mpr hj

variable {X Y : GroupoidScheme Base} (v : Suitable C X) (w : Suitable C Y) (f : X.Hom Y)

theorem immersion_tests (h : SourceCartesian f) (hi : AlgebraicGeometry.IsImmersion f.mapObjects.left)
    [(Space.immersionProperty C Base v.base).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{0,0} C Base v.base)] :
    RelativeProperty C Base v.base (Space.immersionProperty C Base v.base)
      (quotientHom (realize v w f)) :=
  relative_quotient _ (atlas_equiv v w f h) _
    (immersion_yoneda (Space.schemeSiteMap C v.base v.objects w.objects f.mapObjects) hi)

variable {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN) (u : Suitable C (pairPresentation hN))
  (i : Index N) (h3 : 3 ≤ N)

abbrev projectiveHom := realize (projectiveSite s i h3) s.pair (pglInclusion hN i h3).hom
abbrev framedHom := realize (framedSite u i h3) u (weightedInclusion hN i h3).hom

def projective_pullback :
    Bicategory.IsTwoFibreProduct (functorialitySquare (projectiveHom s i h3)) :=
  atlas_square _ _ _ (projective_source hN i h3)

def framed_pullback :
    Bicategory.IsTwoFibreProduct (functorialitySquare (framedHom u i h3)) :=
  atlas_square _ _ _ (weighted_source hN i h3)

theorem projective_tests [(Space.immersionProperty C Base s.pair.base).IsLocalAtTarget
    (Space.Topology.fppf.precoverage.{0,0} C Base s.pair.base)] :
    RelativeProperty C Base s.pair.base (Space.immersionProperty C Base s.pair.base)
      (quotientHom (projectiveHom s i h3)) :=
  immersion_tests (projectiveSite s i h3) s.pair _ (projective_source hN i h3)
    (geometry hN i h3).projectiveImmersion

theorem framed_tests [(Space.immersionProperty C Base u.base).IsLocalAtTarget
    (Space.Topology.fppf.precoverage.{0,0} C Base u.base)] :
    RelativeProperty C Base u.base (Space.immersionProperty C Base u.base)
      (quotientHom (framedHom u i h3)) :=
  immersion_tests (framedSite u i h3) u _ (weighted_source hN i h3)
    (geometry hN i h3).framedImmersion

end NcCubic.Paper.RelativePGL.Stratum
