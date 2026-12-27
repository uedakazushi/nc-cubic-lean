/- On a section of the stabilizer the canonical map on
automorphisms is induced by the morphism of group schemes. -/
module
public import NcCubic.PolarRelativeCartGeometric
public import NcCubic.PolarRelativeCartMap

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

variable {p : m.small.p.Fiber T} (i : inModel a h x m ≅ p)

abbrev imageIsoOf : inModel b k (targetPoint h k f x) n ≅ imagePoint h k f m n p :=
  targetIso (fromForget h k f m n) (imageIso h k f x m n) i

theorem canonical_map (hf : f.group = 𝟙 G) (z : sliceObject a h V ⟶ groupScheme a ((A).map x)) :
    (fromForget h k f m n).morMapAt p p V.hom (actualMul h x V m i z).asIso.hom =
      (actualMul k (targetPoint h k f x) V n (imageIsoOf h k f x m n i)
        (z ≫ groupArrow f ((A).map x))).asIso.hom :=
  transfer_map (fromForget h k f m n) (imageIso h k f x m n) V.hom
    (modelForgetIso h k f x V m n) (modelForget_fac h k f x V m n) i
    (modelAutMulEquiv a h x V m z)
    (modelAutMulEquiv b k (targetPoint h k f x) V n (z ≫ groupArrow f ((A).map x)))
    (modelForget_natural h k f x V m n hf z)

def Canonical : Prop :=
  ∀ (V : Over T) (z : sliceObject a h V ⟶ groupScheme a ((A).map x)),
    (fromForget h k f m n).morMapAt p p V.hom ((actualIso h x m i).hom.app (op V) z).val =
      ((actualIso k (targetPoint h k f x) n (imageIsoOf h k f x m n i)).hom.app (op V)
        (z ≫ groupArrow f ((A).map x))).val

theorem canonical (hf : f.group = 𝟙 G) : Canonical h k f x m n i :=
  fun V z => canonical_map h k f x V m n i hf z

end Geometric
end NcCubic.Paper.RelativeFibre
