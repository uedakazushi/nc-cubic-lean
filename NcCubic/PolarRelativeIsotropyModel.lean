/- The actual automorphism sheaf on any small model of the
quotient is represented by the same group scheme. -/
module
public import NcCubic.PolarRelativeIsoTransport
public import NcCubic.PolarRelativeIsotropyMul
public import NcCubic.PolarRelativeReindex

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


open Descent
variable (m : Model (quotientStack h.realization))

local instance : m.small.p.IsFibered := m.src.isFibered
local instance : m.equivBased.inverse.toFunctor.IsEquivalence :=
  m.equivBased.equiv.isEquivalence_inverse

abbrev toModel := m.src.isFibredOneMorphism m.equivBased.inverse.w
abbrev inModel := transported (toModel a h m) (presented a h x)

def modelAutIso : groupPresheaf a h x ≅
    m.small.p.isomPresheaf (inModel a h x m) (inModel a h x m) :=
  (fullyFaithfulULiftFunctor.whiskeringRight _).preimageIso
    (automorphismIso a h x ≪≫ onAutIso (toModel a h m) inferInstance inferInstance
      (presented a h x))

def modelAutMulEquiv :
    (sliceObject a h V ⟶ groupScheme a ((A).map x)) ≃*
      CategoryTheory.Aut (CategoryTheory.Functor.pullbackFiber m.small.p
        (inModel a h x m) V.hom) :=
  (autMulEquiv a h x V).trans
    (onAut (toModel a h m) inferInstance inferInstance (presented a h x) V)

theorem modelAutMulEquiv_hom (z : sliceObject a h V ⟶ groupScheme a ((A).map x)) :
    (modelAutMulEquiv a h x V m z).asIso.hom =
      ((modelAutIso a h x m).hom.app (op V) z).val := rfl

def RepresentsAut (Z : Over ((A).obj T).left) [GrpObj Z] : Prop :=
  ∃ e : ((Over.post (BigFppfOver.toScheme C Base h.base)).op ⋙ yoneda.obj Z) ≅
      m.small.p.isomPresheaf (inModel a h x m) (inModel a h x m),
    ∀ W : Over T, ∃ j : (sliceObject a h W ⟶ Z) ≃*
      CategoryTheory.Aut (CategoryTheory.Functor.pullbackFiber m.small.p
        (inModel a h x m) W.hom), ∀ z, (j z).asIso.hom = (e.hom.app (op W) z).val

theorem represents_aut : RepresentsAut a h x m (groupScheme a ((A).map x)) :=
  ⟨modelAutIso a h x m,fun W => ⟨modelAutMulEquiv a h x W m,modelAutMulEquiv_hom a h x W m⟩⟩

end Geometric
end NcCubic.Paper.RelativeFibre
