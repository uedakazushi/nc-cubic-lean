/- The comparison with the pullback in the quotient stack is
the one specified by the morphism of fibred categories. -/
module
public import NcCubic.PolarRelativeCartCompare

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


open CategoryTheory.Functor Pseudofunctor
variable (φ : GroupoidInAlgebraicSpaces.Hom X Y)
    (T : BigFppfOver C S hS) (x : X.objects.obj.obj (op T)) (V : Over T)

abbrev nested := movedIso φ V.left (X.objects.obj.map V.hom.op x) (naturalObject φ T x V)

theorem nested_fac :
    Fiber.fiberInclusion.map (nested φ T x V).hom ≫
      (quotientStackMap φ).map ((pointwiseToQuotientStack X).map (cart T V X x)) =
    (pointwiseToQuotientStack Y).map (cart T V Y ((evaluation φ T).obj x)) ≫
      Fiber.fiberInclusion.map (comparisonIso φ T x).hom := by
  let u := (CoGrothendieck.ι (pointPseudo Y) V.left).map (eqToHom (naturalObject φ T x V).symm)
  let v := (quotientPointwiseMap φ).map (cart T V X x)
  have w : u ≫ v = cart T V Y ((evaluation φ T).obj x) := map_cart φ T x V
  have h := quotientStackMap_commutes_naturality φ (cart T V X x)
  have d := congrArg ((pointwiseToQuotientStack Y).map u ≫ ·) h.symm
  rw [← Category.assoc,← Category.assoc ((pointwiseToQuotientStack Y).map u)
    ((pointwiseToQuotientStack Y).map v),
    ← (pointwiseToQuotientStack Y).map_comp u v,w] at d
  exact d

abbrev restrictedCell :=
  preComp Y T ((evaluation φ T).obj x) V ≪≫ nested φ T x V ≪≫
    (mapped φ V.left).mapIso (preComp X T x V).symm

theorem cell_fac :
    Fiber.fiberInclusion.map (restrictedCell φ T x V).hom ≫
      (quotientStackMap φ).map (IsPreFibered.pullbackMap (imageOfSection X T x).property V.hom) =
    IsPreFibered.pullbackMap (imageOfSection Y T ((evaluation φ T).obj x)).property V.hom ≫
      Fiber.fiberInclusion.map (comparisonIso φ T x).hom := by
  let F := (quotientStackMap φ).toFunctor
  change (Fiber.fiberInclusion.map (preComp Y T ((evaluation φ T).obj x) V).hom ≫
      Fiber.fiberInclusion.map (nested φ T x V).hom ≫
      F.map (Fiber.fiberInclusion.map (preComp X T x V).inv)) ≫ F.map _ = _
  rw [Category.assoc,Category.assoc,← F.map_comp,preComp_inv,nested_fac,
    ← Category.assoc,preComp_hom]

end NcCubic.Paper.RelativeFibre.Descent
