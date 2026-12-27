/- Under arbitrary changes to algebraic models of the quotients,
the map on stabilizer schemes still computes the action on the
automorphism groups of every pullback of the point. -/
module
public import NcCubic.PolarRelativeIsotropyForget
public import NcCubic.PolarRelativeIsotropyModel

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 700000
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

local notation "X" => CategoryTheory.Functor.pullbackFiber m.small.p
  (inModel a h x m) V.hom
local notation "Y" => CategoryTheory.Functor.pullbackFiber n.small.p
  (inModel b k (targetPoint h k f x) n) V.hom

def modelForgetIso : (Y) ≅
    (CategoryTheory.Functor.fiberFunctorOfCompEq (m.leg n (quotientStackMap R)).w V.left).obj (X) :=
  Model.fibreLegIso m n (quotientStackMap R) (forgetIso h k f x V)
    ((toModel a h m).mapPullbackFiberIso (presented a h x) V.hom)
    ((toModel b k n).mapPullbackFiberIso (presented b k (targetPoint h k f x)) V.hom)

theorem modelForget_natural (hf : f.group = 𝟙 G)
    (z : sliceObject a h V ⟶ groupScheme a ((A).map x)) :
    (modelAutMulEquiv b k (targetPoint h k f x) V n (z ≫ groupArrow f ((A).map x))).asIso.hom ≫
        (modelForgetIso h k f x V m n).hom =
      (modelForgetIso h k f x V m n).hom ≫
        (CategoryTheory.Functor.fiberFunctorOfCompEq (m.leg n (quotientStackMap R)).w V.left).map
          (modelAutMulEquiv a h x V m z).asIso.hom :=
  Model.fibreLeg_natural m n (quotientStackMap R) (forgetIso h k f x V)
    ((toModel a h m).mapPullbackFiberIso (presented a h x) V.hom)
    ((toModel b k n).mapPullbackFiberIso (presented b k (targetPoint h k f x)) V.hom)
    _ _ (forget_natural h k f x V hf z)

end Geometric
end NcCubic.Paper.RelativeFibre
