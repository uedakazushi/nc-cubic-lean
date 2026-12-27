/- Changing the representative also preserves the factorization
through the pullback comparison. -/
module
public import NcCubic.PolarRelativeCartUnique
public import NcCubic.PolarRelativeIsoLeg

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor Opposite
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

universe u v
variable {B E D : Type 1} [Category.{0} B] [Category.{u} E] [Category.{v} D]
    {p : E ⥤ B} {q : D ⥤ B} [p.IsFibered] [q.IsFibered]
    {F : E ⥤ D} (h : IsFibredOneMorphism p q F) {T V : B}
    {x : p.Fiber T} {y : q.Fiber T} (i : y ≅ (fiberFunctorOfCompEq h.comp_eq T).obj x)
    (f : V ⟶ T)
    (j : pullbackFiber q y f ≅ (fiberFunctorOfCompEq h.comp_eq V).obj (pullbackFiber p x f))
    (hj : Fiber.fiberInclusion.map j.hom ≫ F.map (IsPreFibered.pullbackMap x.property f) =
      IsPreFibered.pullbackMap y.property f ≫ Fiber.fiberInclusion.map i.hom)

variable {x' : p.Fiber T} (b : x ≅ x')

abbrev targetIso := i ≪≫ (fiberFunctorOfCompEq h.comp_eq T).mapIso b
abbrev transferIso := (pullbackFiberIso (targetIso h i b) f).symm ≪≫ j ≪≫
  (fiberFunctorOfCompEq h.comp_eq V).mapIso (pullbackFiberIso b f)

include hj in
theorem transfer_fac :
    Fiber.fiberInclusion.map (transferIso h i f j b).hom ≫
      F.map (IsPreFibered.pullbackMap x'.property f) =
    IsPreFibered.pullbackMap ((fiberFunctorOfCompEq h.comp_eq T).obj x').property f := by
  change (Fiber.fiberInclusion.map (pullbackFiberHom (targetIso h i b).inv f) ≫
      Fiber.fiberInclusion.map j.hom ≫ F.map (Fiber.fiberInclusion.map
        (pullbackFiberHom b.hom f))) ≫ F.map _ = _
  rw [Category.assoc,Category.assoc,← F.map_comp,pullbackFiberHom_fac,F.map_comp,
    ← Category.assoc (Fiber.fiberInclusion.map j.hom),hj,Category.assoc]
  have he : Fiber.fiberInclusion.map i.hom ≫ F.map (Fiber.fiberInclusion.map b.hom) =
      Fiber.fiberInclusion.map (targetIso h i b).hom := rfl
  rw [he,← Category.assoc,pullbackFiberHom_fac,Category.assoc,
    ← CategoryTheory.Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id]
  exact Category.comp_id _

include hj in
theorem transfer_eq : transferIso h i f j b = h.mapPullbackFiberIso x' f := by
  have e := transfer_fac h i f j hj b
  have t : Fiber.fiberInclusion.map (transferIso h i f j b).hom ≫
      F.map (IsPreFibered.pullbackMap x'.property f) =
      IsPreFibered.pullbackMap ((fiberFunctorOfCompEq h.comp_eq T).obj x').property f ≫
        Fiber.fiberInclusion.map (Iso.refl ((fiberFunctorOfCompEq h.comp_eq T).obj x')).hom := by
    rw [e,Iso.refl_hom,CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  apply Iso.ext
  rw [pullback_comparison h _ f _ t,Iso.trans_hom,pullbackFiberIso_hom,
    Iso.refl_hom,pullbackFiberHom_id,Category.id_comp]

end NcCubic.Paper.RelativeFibre.Descent
