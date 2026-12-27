/- Multiplication in the groupoid evaluated on a test object is
the pointwise multiplication of elements stabilizing the cubic. -/
module
public import NcCubic.PolarRelativeIsotropySite
public import Mathlib.CategoryTheory.Endomorphism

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


abbrev pointObject : h.realization.toGroupoidInFunctors.Evaluation (op V.left) :=
  h.realization.objects.obj.map V.hom.op x

def pointLoops : CategoryTheory.End (pointObject a h x V) ≃ Descent.Loops h.realization T x V :=
  CategoryTheory.End.homEquiv.trans (h.realization.toGroupoidInFunctors.evaluationArrowEquiv
    (op V.left) (pointObject a h x V) (pointObject a h x V))

def pointArrow (r : CategoryTheory.End (pointObject a h x V)) :
    (A).obj V.left ⟶ G ⊗ U := (A).map (pointLoops a h x V r).val

theorem pointArrow_mul (r s : CategoryTheory.End (pointObject a h x V)) :
    pointArrow a h x V (r * s) ≫ fst G U =
      (pointArrow a h x V r ≫ fst G U) * (pointArrow a h x V s ≫ fst G U) := by
  let f := pointLoops a h x V r
  let g := pointLoops a h x V s
  have hfg : h.realization.source.hom.app _ f.val = h.realization.target.hom.app _ g.val :=
    f.property.1.trans g.property.2.symm
  have w : pointArrow a h x V r ≫ a.groupoid.source =
      pointArrow a h x V s ≫ a.groupoid.target := congrArg (A).map hfg
  have e := GroupoidScheme.Hom.yonedaSchemePointEquiv_realization_compose C h.base
    a.groupoid h.objects h.arrows h.pairs (op V.left) f.val g.val hfg w
  have hc := congrArg (Space.yonedaSchemePointEquiv C h.base h.arrows (op V.left))
    (h.realization.toGroupoidInFunctors.evaluationArrowEquiv_comp (op V.left)
      (x := pointObject a h x V) (y := pointObject a h x V) (z := pointObject a h x V)
      s.asHom r.asHom)
  have hp : pointArrow a h x V (r * s) =
      a.groupoid.compose (pointArrow a h x V r) (pointArrow a h x V s) w := hc.trans e
  rw [hp]
  change (pullback.lift _ _ w ≫ a.compose) ≫ fst G U = _
  rw [a.compose_lift,lift_fst]

end Geometric
end NcCubic.Paper.RelativeFibre
