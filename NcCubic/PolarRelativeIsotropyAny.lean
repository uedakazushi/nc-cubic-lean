/- Under a change of geometric representative the inclusion of
stabilizers is still the map on the two automorphism sheaves. -/
module
public import NcCubic.PolarRelativeIsotropyConjugate

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 390000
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

variable {p : m.small.p.Fiber T} (i : inModel a h x m ≅ p)

variable {q : n.small.p.Fiber T} (j : inModel b k (targetPoint h k f x) n ≅ q)

def CompatiblePoints : Prop :=
  ∀ V : Over T, ∃ e : CategoryTheory.Functor.pullbackFiber n.small.p q V.hom ≅
      (CategoryTheory.Functor.fiberFunctorOfCompEq (m.leg n (quotientStackMap R)).w V.left).obj
        (CategoryTheory.Functor.pullbackFiber m.small.p p V.hom),
    ∀ z : sliceObject a h V ⟶ groupScheme a ((A).map x),
      (actualMul k (targetPoint h k f x) V n j (z ≫ groupArrow f ((A).map x))).asIso.hom ≫
          e.hom = e.hom ≫
          (CategoryTheory.Functor.fiberFunctorOfCompEq (m.leg n (quotientStackMap R)).w V.left).map
            (actualMul h x V m i z).asIso.hom

theorem compatible_points (hf : f.group = 𝟙 G) :
    CompatiblePoints h k f x m n i j := by
  intro V
  let F := CategoryTheory.Functor.fiberFunctorOfCompEq (m.leg n (quotientStackMap R)).w V.left
  let u := (CategoryTheory.Functor.pullbackFiberIso i V.hom).symm
  let v := (CategoryTheory.Functor.pullbackFiberIso j V.hom).symm
  let w := modelForgetIso h k f x V m n
  refine ⟨v ≪≫ w ≪≫ F.mapIso u.symm,?_⟩
  intro z
  exact conjugated F u v w _ _ (modelForget_natural h k f x V m n hf z)

end Geometric
end NcCubic.Paper.RelativeFibre
