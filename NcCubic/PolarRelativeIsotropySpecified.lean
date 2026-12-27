/- The pair of automorphism sheaves at a specified object and
its image under the given stack morphism. -/
module
public import NcCubic.PolarRelativeIsotropyAny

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

variable (p : m.small.p.Fiber T)

abbrev imagePoint :=
  (CategoryTheory.Functor.fiberFunctorOfCompEq (m.leg n (quotientStackMap R)).w T).obj p

def IdentifiesAut : Prop :=
  RepresentsPoint h m p (groupScheme a ((A).map x)) ∧
  RepresentsPoint k n (imagePoint h k f m n p) (groupScheme b ((A).map x ≫ f.objects)) ∧
  ∃ (i : inModel a h x m ≅ p)
    (j : inModel b k (targetPoint h k f x) n ≅ imagePoint h k f m n p),
    CompatiblePoints h k f x m n i j

theorem identifies_aut (hf : f.group = 𝟙 G) (i : inModel a h x m ≅ p)
    (j : inModel b k (targetPoint h k f x) n ≅ imagePoint h k f m n p) :
    IdentifiesAut h k f x m n p :=
  ⟨represents_point h x m i,represents_point k (targetPoint h k f x) n j,i,j,
    compatible_points h k f x m n i j hf⟩

end Geometric
end NcCubic.Paper.RelativeFibre
