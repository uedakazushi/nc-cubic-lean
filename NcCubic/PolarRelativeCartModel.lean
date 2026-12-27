/- The comparison on arbitrary models of the quotients factors
the corresponding pullback arrows. -/
module
public import NcCubic.PolarRelativeCartLeg

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent.Model
open CategoryTheory CategoryTheory.Functor
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {X Y : BasedCategory.{1,1} C}
    (m : Model X) (n : Model Y) (f : X ⥤ᵇ Y)
    [X.p.IsFibered] [Y.p.IsFibered] {U V : C}

local instance : m.small.p.IsFibered := m.src.isFibered
local instance : n.small.p.IsFibered := n.src.isFibered

abbrev vm := m.src.isFibredOneMorphism m.equivBased.inverse.w

theorem counit_fac (x : X.p.Fiber U) (a : V ⟶ U) :
    Fiber.fiberInclusion.map (m.fibreCounit (pullbackFiber X.p x a)).inv ≫
      m.equivBased.functor.map
        (m.equivBased.inverse.map (IsPreFibered.pullbackMap x.property a)) =
    IsPreFibered.pullbackMap x.property a ≫ Fiber.fiberInclusion.map (m.fibreCounit x).inv := by
  have e : m.equivBased.functor.map
        (m.equivBased.inverse.map (IsPreFibered.pullbackMap x.property a)) ≫
          Fiber.fiberInclusion.map (m.fibreCounit x).hom =
      Fiber.fiberInclusion.map (m.fibreCounit (pullbackFiber X.p x a)).hom ≫
        IsPreFibered.pullbackMap x.property a :=
    m.equivBased.counitIso.hom.toNatTrans.naturality (IsPreFibered.pullbackMap x.property a)
  apply (cancel_mono (Fiber.fiberInclusion.map (m.fibreCounit x).hom)).mp
  rw [Category.assoc,e,← Category.assoc,← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.assoc,
    ← CategoryTheory.Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

variable {x : X.p.Fiber U} {y : Y.p.Fiber U}
    (p : y ≅ (fiberFunctorOfCompEq f.w U).obj x) (a : V ⟶ U)
    (q : pullbackFiber Y.p y a ≅ (fiberFunctorOfCompEq f.w V).obj (pullbackFiber X.p x a))

abbrev down := m.fibreLegIso n f p (Iso.refl _) (Iso.refl _)
abbrev downRestriction := m.fibreLegIso n f q
  (m.vm.mapPullbackFiberIso x a) (n.vm.mapPullbackFiberIso y a)

theorem down_fac (hq : Fiber.fiberInclusion.map q.hom ≫
      f.map (IsPreFibered.pullbackMap x.property a) =
    IsPreFibered.pullbackMap y.property a ≫ Fiber.fiberInclusion.map p.hom) :
    Fiber.fiberInclusion.map (m.downRestriction n f a q).hom ≫
      (m.leg n f).map (IsPreFibered.pullbackMap ((m.toSmall U).obj x).property a) =
    IsPreFibered.pullbackMap ((n.toSmall U).obj y).property a ≫
      Fiber.fiberInclusion.map (m.down n f p).hom := by
  have e := across m.equivBased.inverse.toFunctor m.equivBased.functor.toFunctor f.toFunctor
    n.equivBased.inverse.toFunctor (IsPreFibered.pullbackMap x.property a)
    (IsPreFibered.pullbackMap y.property a)
    (IsPreFibered.pullbackMap ((m.toSmall U).obj x).property a)
    (IsPreFibered.pullbackMap ((n.toSmall U).obj y).property a)
    (Fiber.fiberInclusion.map (m.vm.mapPullbackFiberIso x a).inv)
    (Fiber.fiberInclusion.map (n.vm.mapPullbackFiberIso y a).hom)
    (Fiber.fiberInclusion.map p.hom) (Fiber.fiberInclusion.map q.hom)
    _ _ (m.vm.mapPullbackFiberIso_inv_fac x a) (n.vm.mapPullbackFiberIso_hom_fac y a)
    hq (m.counit_fac x a)
  refine e.trans (congrArg (_ ≫ ·) ?_)
  unfold down fibreLegIso
  rw [Iso.trans_hom,Iso.refl_hom,Category.id_comp,Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom,Iso.refl_inv,
    CategoryTheory.Functor.map_id]
  exact congrArg Fiber.fiberInclusion.map (Category.comp_id ((n.toSmall U).map
    (p ≪≫ (fiberFunctorOfCompEq f.w U).mapIso (m.fibreCounit x).symm).hom)).symm

end NcCubic.Paper.RelativeFibre.Descent.Model
