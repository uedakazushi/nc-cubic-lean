/- The simultaneous comparison at a section of the atlas is
the cartesian comparison of the given map of fibred categories. -/
module
public import NcCubic.PolarRelativeIsotropySpecified
public import NcCubic.PolarRelativeCartModel
public import NcCubic.PolarRelativeCartMorphism

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 520000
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


open Descent
variable (m : Model (quotientStack h.realization))
    (n : Model (quotientStack k.realization))

local instance : m.small.p.IsFibered := m.src.isFibered
local instance : n.small.p.IsFibered := n.src.isFibered

open CategoryTheory.Functor

abbrev imageIso : inModel b k (targetPoint h k f x) n ≅
    imagePoint h k f m n (inModel a h x m) :=
  m.down n (quotientStackMap R) (comparisonIso R T x)

abbrev fromForget := n.src.isFibredOneMorphism (m.leg n (quotientStackMap R)).w

theorem modelForget_fac :
    Fiber.fiberInclusion.map (modelForgetIso h k f x V m n).hom ≫
      (m.leg n (quotientStackMap R)).map
        (IsPreFibered.pullbackMap (inModel a h x m).property V.hom) =
    IsPreFibered.pullbackMap (inModel b k (targetPoint h k f x) n).property V.hom ≫
      Fiber.fiberInclusion.map (imageIso h k f x m n).hom :=
  m.down_fac n (quotientStackMap R) (comparisonIso R T x) V.hom
    (restrictedCell R T x V) (cell_fac R T x V)

end Geometric
end NcCubic.Paper.RelativeFibre
