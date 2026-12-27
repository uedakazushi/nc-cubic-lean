/- The natural 044V isomorphism is multiplicative on every
member of the fppf slice of the field-valued object. -/
module
public import NcCubic.PolarRelativeIsotropyApp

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


def autMulEquiv :
    (sliceObject a h V ⟶ groupScheme a ((A).map x)) ≃*
      CategoryTheory.Aut (restriction a h x V) where
  toEquiv := autOnSections a h x V
  map_mul' z w := by
    obtain ⟨r,rfl⟩ := (pointMulEquiv a h x V).surjective z
    obtain ⟨s,rfl⟩ := (pointMulEquiv a h x V).surjective w
    rw [← map_mul]
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change (autOnSections a h x V (pointMulEquiv a h x V (r*s))).asIso.hom =
      (autOnSections a h x V (pointMulEquiv a h x V s)).asIso.hom ≫
        (autOnSections a h x V (pointMulEquiv a h x V r)).asIso.hom
    rw [autOnSections_point,autOnSections_point,
      autOnSections_point,CategoryTheory.End.mul_asHom,CategoryTheory.Functor.map_comp]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem autMulEquiv_hom (z : sliceObject a h V ⟶ groupScheme a ((A).map x)) :
    (autMulEquiv a h x V z).asIso.hom =
      ((automorphismIso a h x).hom.app (op V) (ULift.up z)).val := rfl

end Geometric
end NcCubic.Paper.RelativeFibre
