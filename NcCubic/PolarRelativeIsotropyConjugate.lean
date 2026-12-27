/- The two stabilizer groups act on any representative of the
given stack objects, via conjugation by an isomorphism of objects. -/
module
public import NcCubic.PolarRelativeConjPresheaf
public import NcCubic.PolarRelativeIsotropyCompat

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

def actualIso :
    groupPresheaf a h x ≅ m.small.p.isomPresheaf p p :=
  modelAutIso a h x m ≪≫ conjPresheaf i

def actualMul :
    (sliceObject a h V ⟶ groupScheme a ((A).map x)) ≃*
      CategoryTheory.Aut (CategoryTheory.Functor.pullbackFiber m.small.p p V.hom) :=
  (modelAutMulEquiv a h x V m).trans (conjAut i V)

theorem actualMul_hom (z : sliceObject a h V ⟶ groupScheme a ((A).map x)) :
    (actualMul h x V m i z).asIso.hom = ((actualIso h x m i).hom.app (op V) z).val := rfl

def RepresentsPoint (q : m.small.p.Fiber T) (Z : Over ((A).obj T).left) [GrpObj Z] : Prop :=
  ∃ e : ((Over.post (BigFppfOver.toScheme C Base h.base)).op ⋙ yoneda.obj Z) ≅
      m.small.p.isomPresheaf q q,
    ∀ W : Over T, ∃ j : (sliceObject a h W ⟶ Z) ≃*
      CategoryTheory.Aut (CategoryTheory.Functor.pullbackFiber m.small.p q W.hom),
        ∀ z, (j z).asIso.hom = (e.hom.app (op W) z).val

include i in
theorem represents_point : RepresentsPoint h m p (groupScheme a ((A).map x)) :=
  ⟨actualIso h x m i,fun W => ⟨actualMul h x W m i,actualMul_hom h x W m i⟩⟩

end Geometric
end NcCubic.Paper.RelativeFibre
