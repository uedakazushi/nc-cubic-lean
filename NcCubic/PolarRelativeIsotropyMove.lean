/- The map of evaluated groups agrees with the morphism of
stabilizer schemes on every member of the slice site. -/
module
public import NcCubic.PolarRelativeIsoPresentation
public import NcCubic.PolarRelativeIsotropyMul
public import NcCubic.PolarRelativeIsotropyHom

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme Opposite CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

namespace Geometric
variable {C : BigFppfSite.{0}} {G U W : Over Base} [GrpObj G]
    {a : PointAction G U} {b : PointAction G W} (h : Suitable C a.groupoid)
    (k : Suitable C b.groupoid) (f : PointAction.Map a b) {T : BigFppfOver C Base h.base}
    (x : T ⟶ h.objectSite) (V : Over T)

local notation "A" => Space.siteToOver C h.base
local notation "R" => realize h k f.hom


abbrev targetPoint : T ⟶ k.objectSite :=
  x ≫ schemeSiteMap C h.base h.objects k.objects f.objects

theorem move_point :
    (Descent.evaluation R V.left).obj (pointObject a h x V) =
      pointObject b k (targetPoint h k f x) V :=
  by
    have e := (R).toGroupoidHom.mapObjects.naturality_apply V.hom.op x
    exact e

abbrev moveEnd := Descent.movedEnd R V.left (pointObject a h x V) (move_point h k f x V)

theorem move_arrow (r : CategoryTheory.End (pointObject a h x V)) :
    pointArrow b k (targetPoint h k f x) V (moveEnd h k f x V r) =
      pointArrow a h x V r ≫ f.arrows := by
  have e := Descent.movedEnd_arrow R V.left (pointObject a h x V)
    (move_point h k f x V) r
  exact congrArg (A).map e

theorem move_equiv (hf : f.group = 𝟙 G) (r : CategoryTheory.End (pointObject a h x V)) :
    pointMulEquiv b k (targetPoint h k f x) V (moveEnd h k f x V r) =
      pointMulEquiv a h x V r ≫ groupArrow f ((A).map x) := by
  apply (sectionEquiv b ((A).map (targetPoint h k f x)) (sliceObject b k V)).injective
  apply Subtype.ext
  have e := congrArg Subtype.val (sectionEquiv_arrow f ((A).map x) hf
    (pointEquiv a h x V r))
  refine (pointEquiv_coord b k (targetPoint h k f x) V (moveEnd h k f x V r)).trans ?_
  refine Eq.trans ?_ e.symm
  change _ = (sectionEquiv a ((A).map x) (sliceObject a h V) (pointEquiv a h x V r)).val
  rw [pointEquiv_coord,move_arrow,Category.assoc,f.first,hf,Category.comp_id]
  rfl

end Geometric
end NcCubic.Paper.RelativeFibre
