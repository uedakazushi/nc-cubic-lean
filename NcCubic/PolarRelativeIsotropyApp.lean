/- The isomorphism of presheaves sends a group element to the
automorphism obtained by applying the presentation to that arrow. -/
module
public import NcCubic.PolarRelativeIsotropyCoord
public import NcCubic.PolarRelativeIsoSections

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 310000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme Opposite CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

namespace Geometric
variable {C : BigFppfSite.{0}} {G U : Over Base} [GrpObj G]
    (a : PointAction G U) (h : Suitable C a.groupoid) {T : BigFppfOver C Base h.base}
    (x : T ⟶ h.objectSite) (V : Over T)

local notation "A" => Space.siteToOver C h.base


abbrev restriction :=
  CategoryTheory.Functor.pullbackFiber (quotientStack h.realization).p
    (presented a h x) V.hom

def autOnSections :
    (sliceObject a h V ⟶ groupScheme a ((A).map x)) ≃
      CategoryTheory.Aut (restriction a h x V) :=
  Equiv.ulift.symm.trans (((automorphismIso a h x).app (op V)).toEquiv.trans
    (Descent.isoSections _ (presented a h x) V))

abbrev comparison := presentedPullbackIso h.realization T x (presented a h x) rfl V

theorem autOnSections_point (r : CategoryTheory.End (pointObject a h x V)) :
    (autOnSections a h x V (pointMulEquiv a h x V r)).asIso.hom =
      (comparison a h x V).hom ≫
        (pointwiseToQuotientStackFiber h.realization V.left).map r.asHom ≫
          (comparison a h x V).inv := by
  let E := Descent.loopEquiv h.realization T x V
  let p := E.symm (pointLoops a h x V r)
  have ep : E p = pointLoops a h x V r := E.apply_symm_apply _
  have hs : (isotropyIso a h x).hom.app (op V) p = pointMulEquiv a h x V r :=
    congrArg (fun z => overEquiv a ((A).map x) ((A).map V.hom) (loopSection a h x V z)) ep
  let e := isomPresheafPullbackIso h.realization T x x (presented a h x)
    (presented a h x) rfl rfl
  rw [← hs]
  change (e.hom.app (op V) (ULift.up ((isotropyIso a h x).inv.app (op V)
    ((isotropyIso a h x).hom.app (op V) p)))).val = _
  rw [Iso.hom_inv_id_app_apply]
  have hp := isomPresheafPullbackIso_hom_app h.realization T x x (presented a h x)
    (presented a h x) rfl rfl V r.asHom p (congrArg Subtype.val ep)
  exact congrArg Subtype.val hp

end Geometric
end NcCubic.Paper.RelativeFibre
