/- The top arrow of the relative forgetful square is the restriction of
the affine family of solutions to the smooth cubic locus. -/
module
public import NcCubic.PaperAutStackSite
public import NcCubic.PolarRelativeRealize
public import NcCubic.PaperRelativeSchemePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.FunctorialityAuxiliarySpaces

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace NcCubic.Paper.AutStack

open SchemeOrbit RelativeScheme RelativeFibre StackQuotient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] (hN : 0 < N)
  (hP : Suitable C (pairPresentation hN)) (hU : Suitable C (cubicPresentation hN))

abbrev forgetHom := realize hP hU (RelativeScheme.forget hN).hom

abbrev objectProjection : hP.objectSite ⟶ hU.objectSite :=
  Space.schemeSiteMap C hP.base hP.objects hU.objects (RelativeScheme.projection hN)

theorem objects_eq :
    (forgetHom hN hP hU).objectsMap.hom = yoneda.map (objectProjection hN hP hU) :=
  rfl

theorem objects_affine :
    Space.IsAffineHom C Base hP.base (forgetHom hN hP hU).objectsMap.hom :=
  affine_yoneda (objectProjection hN hP hU) (projection_affine hN)

theorem objects_locallyFiniteType :
    Space.IsLocallyOfFiniteType C Base hP.base (forgetHom hN hP hU).objectsMap.hom := by
  apply locallyFiniteType_yoneda (objectProjection hN hP hU)
  change LocallyOfFiniteType (RelativeScheme.projection hN).left
  have := projection_finite hN
  infer_instance

end NcCubic.Paper.AutStack
