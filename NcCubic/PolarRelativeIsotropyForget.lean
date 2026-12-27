/- Comparison of automorphisms under the forgetful map, before
choosing a small model. The comparison isomorphism depends only on
the point and the member of the site, and works for all sections. -/
module
public import NcCubic.PolarRelativeIsotropyMove
public import NcCubic.PolarRelativeIsoLeg

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 710000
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


def forgetIso : restriction b k (targetPoint h k f x) V ≅
    (Descent.mapped R V.left).obj (restriction a h x V) :=
  comparison b k (targetPoint h k f x) V ≪≫
    Descent.movedIso R V.left (pointObject a h x V) (move_point h k f x V) ≪≫
    (Descent.mapped R V.left).mapIso (comparison a h x V).symm

theorem forget_natural (hf : f.group = 𝟙 G)
    (z : sliceObject a h V ⟶ groupScheme a ((A).map x)) :
    (autMulEquiv b k (targetPoint h k f x) V (z ≫ groupArrow f ((A).map x))).asIso.hom ≫
        (forgetIso h k f x V).hom =
      (forgetIso h k f x V).hom ≫
        (Descent.mapped R V.left).map (autMulEquiv a h x V z).asIso.hom := by
  obtain ⟨r,rfl⟩ := (pointMulEquiv a h x V).surjective z
  rw [← move_equiv h k f x V hf r]
  change (autOnSections b k (targetPoint h k f x) V _).asIso.hom ≫ _ =
    _ ≫ (Descent.mapped R V.left).map (autOnSections a h x V _).asIso.hom
  rw [autOnSections_point,autOnSections_point]
  exact Descent.conjugated (Descent.mapped R V.left) (comparison a h x V)
    (comparison b k (targetPoint h k f x) V)
    (Descent.movedIso R V.left (pointObject a h x V) (move_point h k f x V))
    _ _ (Descent.moved_natural R V.left (pointObject a h x V) (move_point h k f x V) r)

end Geometric
end NcCubic.Paper.RelativeFibre
