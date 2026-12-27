/- A comparison of automorphism maps is preserved on replacing
both the source and target by equivalent models over the base. -/
module
public import NcCubic.PolarRelativeReindex

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

universe u v
theorem conjugated {D E : Type 1} [Category.{u} D] [Category.{v} E]
    {d d' : D} {e e' : E} (F : D ⥤ E) (i : d ≅ d') (j : e ≅ e') (p : e' ≅ F.obj d')
    (u : d' ⟶ d') (v : e' ⟶ e') (hv : v ≫ p.hom = p.hom ≫ F.map u) :
    (j.hom ≫ v ≫ j.inv) ≫ (j ≪≫ p ≪≫ F.mapIso i.symm).hom =
      (j ≪≫ p ≪≫ F.mapIso i.symm).hom ≫ F.map (i.hom ≫ u ≫ i.inv) := by
  simp only [Iso.trans_hom,Category.assoc,Iso.inv_hom_id_assoc,CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  rw [← Category.assoc v p.hom,hv,Category.assoc p.hom]
  rw [← Category.assoc (F.map i.inv) (F.map i.hom),← F.map_comp i.inv i.hom,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]


namespace Model
variable {C : Type 1} [Category.{0} C] {X Y : BasedCategory.{1,1} C}
    (m : Model X) (n : Model Y) (f : X ⥤ᵇ Y) {U : C}
    {x : X.p.Fiber U} {y : Y.p.Fiber U}

abbrev toSmall (U : C) := fiberFunctorOfCompEq m.equivBased.inverse.w U
abbrev fromSmall (U : C) := fiberFunctorOfCompEq m.equivBased.functor.w U

def fibreCounit (x : X.p.Fiber U) :
    (m.fromSmall U).obj ((m.toSmall U).obj x) ≅ x := by
  have := m.tgt.fiber_isGroupoid U
  let q : (m.fromSmall U).obj ((m.toSmall U).obj x) ⟶ x :=
    ⟨m.equivBased.counitIso.hom.toNatTrans.app x.val,
      m.equivBased.counitIso.hom.isHomLift x.property⟩
  exact asIso q

theorem fibreCounit_natural {z : X.p.Fiber U} (u : x ⟶ z) :
    u ≫ (m.fibreCounit z).inv = (m.fibreCounit x).inv ≫
      (m.fromSmall U).map ((m.toSmall U).map u) := by
  have h : (m.fromSmall U).map ((m.toSmall U).map u) ≫ (m.fibreCounit z).hom =
      (m.fibreCounit x).hom ≫ u :=
    Fiber.hom_ext (m.equivBased.counitIso.hom.toNatTrans.naturality u.val)
  apply (cancel_mono (m.fibreCounit z).hom).mp
  rw [Category.assoc,Category.assoc,h,Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]

local notation "F" => fiberFunctorOfCompEq f.w U
local notation "A" => m.toSmall U
local notation "B" => m.fromSmall U
local notation "D" => n.toSmall U
local notation "L" => (B) ⋙ (F) ⋙ (D)

variable (p : y ≅ (fiberFunctorOfCompEq f.w U).obj x)
    {x' : m.small.p.Fiber U} {y' : n.small.p.Fiber U}
    (i : x' ≅ (m.toSmall U).obj x) (j : y' ≅ (n.toSmall U).obj y)

def fibreLegIso : y' ≅ (fiberFunctorOfCompEq (m.leg n f).w U).obj x' :=
  j ≪≫ (D).mapIso (p ≪≫ (F).mapIso (m.fibreCounit x).symm) ≪≫ (L).mapIso i.symm

theorem fibreLeg_natural (u : x ⟶ x) (v : y ⟶ y)
    (hv : v ≫ p.hom = p.hom ≫ (F).map u) :
    (j.hom ≫ (D).map v ≫ j.inv) ≫ (m.fibreLegIso n f p i j).hom =
      (m.fibreLegIso n f p i j).hom ≫ (fiberFunctorOfCompEq (m.leg n f).w U).map
        (i.hom ≫ (A).map u ≫ i.inv) := by
  refine conjugated (L) i j ((D).mapIso (p ≪≫ (F).mapIso (m.fibreCounit x).symm))
    ((A).map u) ((D).map v) ?_
  simp only [Functor.comp_map,Functor.mapIso_hom,Iso.trans_hom,Iso.symm_hom]
  rw [← (D).map_comp,← (D).map_comp]
  apply congrArg (D).map
  rw [← Category.assoc,hv,Category.assoc,Category.assoc,← (F).map_comp,
    ← (F).map_comp,fibreCounit_natural]

end Model
end NcCubic.Paper.RelativeFibre.Descent
