/- Uniqueness of the comparison with a pullback and the map
of morphism presheaves evaluated on an automorphism. -/
module
public import NcCubic.PolarRelativeIsoTransport
public import NcCubic.PolarRelativeConjPresheaf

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

include hj in
theorem pullback_comparison :
    j = pullbackFiberIso i f ≪≫ h.mapPullbackFiberIso x f := by
  apply Iso.ext
  apply (cancel_mono (h.mapPullbackFiberIso x f).inv).mp
  rw [Iso.trans_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id,pullbackFiberIso_hom]
  apply pullbackFiberHom_uniq
  rw [CategoryTheory.Functor.map_comp,Category.assoc,h.mapPullbackFiberIso_inv_fac,hj]

include hj in
theorem map_of_compare
    (u : pullbackFiber p x f ⟶ pullbackFiber p x f)
    (v : pullbackFiber q y f ⟶ pullbackFiber q y f)
    (hv : v ≫ j.hom = j.hom ≫ (fiberFunctorOfCompEq h.comp_eq V).map u) :
    h.morMapAt x x f u = pullbackFiberHom i.inv f ≫ v ≫ pullbackFiberHom i.hom f := by
  rw [pullback_comparison h i f j hj,Iso.trans_hom] at hv
  rw [h.morMapAt_def]
  apply (cancel_mono (h.mapPullbackFiberIso x f).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,Category.assoc,← pullbackFiberIso_hom i, hv,← pullbackFiberIso_inv i,
    Category.assoc, Iso.inv_hom_id_assoc]

end NcCubic.Paper.RelativeFibre.Descent
