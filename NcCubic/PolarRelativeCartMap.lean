/- The homomorphism on sections of the isomorphism sheaves is
the induced map of the 1-morphism of fibred categories. -/
module
public import NcCubic.PolarRelativeCartReps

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

include hj in
theorem transfer_map (z : CategoryTheory.Aut (pullbackFiber p x f))
    (w : CategoryTheory.Aut (pullbackFiber q y f))
    (hw : w.asIso.hom ≫ j.hom = j.hom ≫ (fiberFunctorOfCompEq h.comp_eq V).map z.asIso.hom) :
    h.morMapAt x' x' f (conjAut b (Over.mk f) z).asIso.hom =
      (conjAut (targetIso h i b) (Over.mk f) w).asIso.hom := by
  have he : (conjAut (targetIso h i b) (Over.mk f) w).asIso.hom ≫
        (transferIso h i f j b).hom =
      (transferIso h i f j b).hom ≫ (fiberFunctorOfCompEq h.comp_eq V).map
        (conjAut b (Over.mk f) z).asIso.hom :=
    conjugated (fiberFunctorOfCompEq h.comp_eq V) (pullbackFiberIso b f).symm
      (pullbackFiberIso (targetIso h i b) f).symm j z.asIso.hom w.asIso.hom hw
  rw [transfer_eq h i f j hj b] at he
  rw [h.morMapAt_def,← Category.assoc,← he,Category.assoc,Iso.hom_inv_id]
  exact Category.comp_id _

end NcCubic.Paper.RelativeFibre.Descent
