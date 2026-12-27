/- The presentation comparisons factor the chosen cartesian
arrows, including their compatibility with a morphism of quotients. -/
module
public import NcCubic.PolarRelativeCartLift

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


open CategoryTheory.Functor Pseudofunctor
variable (X : GroupoidInAlgebraicSpaces C S hS B)
    (T : BigFppfOver C S hS) (x : X.objects.obj.obj (op T)) (V : Over T)

abbrev imageOfSection := (pointwiseToQuotientStackFiber X T).obj x
abbrev preComp := presentedPullbackIso X T x (imageOfSection X T x) rfl V

theorem preComp_hom :
    Fiber.fiberInclusion.map (preComp X T x V).hom ≫
      (pointwiseToQuotientStack X).map (cart T V X x) =
    IsPreFibered.pullbackMap (imageOfSection X T x).property V.hom := by
  unfold preComp presentedPullbackIso
  rw [Iso.trans_hom,CategoryTheory.Functor.map_comp,Category.assoc,
    fiberIsoOfCartesian_hom_fac,pullbackFiberIso_hom,pullbackFiberHom_fac]
  simp only [imageOfSection,eqToIso_refl,Iso.refl_hom,CategoryTheory.Functor.map_id]
  exact Category.comp_id _

theorem preComp_inv :
    Fiber.fiberInclusion.map (preComp X T x V).inv ≫
      IsPreFibered.pullbackMap (imageOfSection X T x).property V.hom =
    (pointwiseToQuotientStack X).map (cart T V X x) := by
  rw [← preComp_hom,← Category.assoc,← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]

end NcCubic.Paper.RelativeFibre.Descent
