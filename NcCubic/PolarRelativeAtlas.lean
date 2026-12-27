/- The base change of the relative forgetful map along the cubic
atlas. Stacks 04ZN applies since the source square is cartesian.
We record the canonical comparison as well as 2-terminality. -/
module
public import NcCubic.PolarRelativeProduct
public import StacksFrontier.CategoryTheory.Sites.Stackification.TransportAlongEquivalenceOver
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonSurjectivity

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme

theorem atlas_equiv_aux {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {X Y : GroupoidInAlgebraicSpaces C S hS B}
    (f : GroupoidInAlgebraicSpaces.Hom X Y)
    (h : IsPullback f.toGroupoidHom.mapArrows X.source.hom Y.source.hom
      f.toGroupoidHom.mapObjects) : (functorialityComparison f).IsEquivalence := by
  have := functorialityComparison_full f h
  have := functorialityComparison_faithful f
  have := (liftedFibredCategory_isStack X.objects).isFibered
  obtain ⟨e⟩ := isEquivalenceOver_functorialityTwoFibreProduct f
    (liftedFibredCategory_isStack X.objects).hasEffectiveDescent
    (isFibredOneMorphism_functorialityComparison f)
    (locallyEssSurjOnFibers_functorialityComparison f h)
  exact e.toEquivalence.isEquivalence_functor

variable {C : BigFppfSite.{0}} {X Y : GroupoidScheme Base}
    (hX : Suitable C X) (hY : Suitable C Y) (f : X.Hom Y)

theorem atlas_equiv (h : SourceCartesian f) :
    (functorialityComparison (realize hX hY f)).IsEquivalence :=
  atlas_equiv_aux (realize hX hY f) (realize_source hX hY f h)

def atlas_square (h : SourceCartesian f) :
    Bicategory.IsTwoFibreProduct (functorialitySquare (realize hX hY f)) :=
  isTwoFibreProduct_functorialitySquare_of_isPullback (realize hX hY f) (realize_source hX hY f h)

def forget_atlas {N : ℕ} [NeZero N] (hN : 0 < N)
    (hP : Suitable C (pairPresentation hN)) (hU : Suitable C (cubicPresentation hN)) :
    Bicategory.IsTwoFibreProduct
      (functorialitySquare (realize hP hU (RelativeScheme.forget hN).hom)) :=
  atlas_square hP hU (RelativeScheme.forget hN).hom (RelativeScheme.forget_pullback hN)

end NcCubic.Paper.RelativeFibre
