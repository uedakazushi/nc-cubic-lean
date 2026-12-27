/- The group structure represented on the fibre agrees with
composition of the automorphisms in the evaluated groupoid. -/
module
public import NcCubic.PolarRelativeIsotropyEval
public import NcCubic.PolarRelativeIsotropyAut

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


abbrev sliceObject : Over ((A).obj T).left :=
  (Over.post (BigFppfOver.toScheme C Base h.base)).obj V

def anchor : test (T := (A).obj T) (sliceObject a h V) ⟶ (A).obj V.left :=
  Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w ((A).map V.hom)).symm)

def pointEquiv : CategoryTheory.End (pointObject a h x V) ≃
    (sliceObject a h V ⟶ groupScheme a ((A).map x)) :=
  (pointLoops a h x V).trans ((Equiv.ofBijective _ (loopSection_bijective a h x V)).trans
    (overEquiv a ((A).map x) ((A).map V.hom)))

theorem pointEquiv_coord (r : CategoryTheory.End (pointObject a h x V)) :
    (sectionEquiv a ((A).map x) (sliceObject a h V) (pointEquiv a h x V r)).val =
      anchor a h V ≫ pointArrow a h x V r ≫ fst G U := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]
  have e := congrArg (fun k => (k ≫ fst G U).left)
    (loopSection_arrow a h x V (pointLoops a h x V r))
  exact e

def pointMulEquiv : CategoryTheory.End (pointObject a h x V) ≃*
    (sliceObject a h V ⟶ groupScheme a ((A).map x)) where
  toEquiv := pointEquiv a h x V
  map_mul' r s := by
    apply (sectionEquiv a ((A).map x) (sliceObject a h V)).injective
    rw [map_mul]
    apply Subtype.ext
    change (sectionEquiv a ((A).map x) _ (pointEquiv a h x V (r*s))).val =
      (sectionEquiv a ((A).map x) _ (pointEquiv a h x V r)).val *
      (sectionEquiv a ((A).map x) _ (pointEquiv a h x V s)).val
    rw [pointEquiv_coord,pointEquiv_coord,pointEquiv_coord,pointArrow_mul,MonObj.comp_mul]

end Geometric
end NcCubic.Paper.RelativeFibre
