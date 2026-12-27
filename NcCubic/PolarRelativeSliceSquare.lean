/- A comparison with a represented 2-fibre product induces a
cartesian square for the literal slice models of the two schemes. -/
module
public import NcCubic.PolarRelativeSlice
public import NcCubic.PolarRelativeAlgebraicSquare

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace Descent
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {W X Y Z : GroupoidScheme S}
    (hW : Suitable C W) (hX : Suitable C X) (hY : Suitable C Y) (hZ : Suitable C Z)
    (a : Model (quotientStack hX.realization)) (c : Model (quotientStack hZ.realization))
    (i : W.Hom X) (p : W.Hom Y) (q : X.Hom Z) (g : Y.Hom Z)

theorem slice_square
    (u : represented hW.realization ⥤ᵇ
      product (quotientStackMap (realize hX hZ q)) (fromObject (realize hY hZ g)))
    (hu : CategoryTheory.Functor.IsEquivalenceOver (represented hW.realization).p
      (product (quotientStackMap (realize hX hZ q)) (fromObject (realize hY hZ g))).p u.toFunctor)
    (e : (u.comp (first _ _)).toFunctor = (fromObject (realize hW hX i)).toFunctor)
    (e' : u.comp (second _ _) ≅ liftedAssociatedMap (realize hW hY p).objectsMap) :
    Square (throughAtlas hW hX i a)
      (schemeFibredCategoryMap C S hW.base
        (schemeSiteMap C hW.base hW.objects hY.objects p.mapObjects))
      (a.mor c (quotientStackMap (realize hX hZ q))) (throughAtlas hY hZ g c) := by
  have s := Model.square a (sliceModel hY) c (sliceModel hW)
    (fromObject (realize hW hX i)) (liftedAssociatedMap (realize hW hY p).objectsMap)
    (quotientStackMap (realize hX hZ q)) (fromObject (realize hY hZ g)) u hu (eqToIso (based_eq e)) e'
  rw [slice_leg,slice_leg,slice_map] at s
  exact s

end Descent
end NcCubic.Paper.RelativeFibre
