/- The unstackified pointwise groupoid used in the definition of the
quotient stack, with the same universe enlargement on every corner. -/
module
public import NcCubic.PolarRelativeDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

def pre (f : GroupoidInAlgebraicSpaces.Hom X Y) : quotientPrestack X ⥤ᵇ quotientPrestack Y where
  toFunctor := (quotientPrestackEquivalence X).inverse ⋙
    (quotientPointwiseMap f).toFunctor ⋙ (quotientPrestackEquivalence Y).functor
  w := by
    rw [Functor.assoc,Functor.assoc,quotientPrestackEquivalence_comp,
      (quotientPointwiseMap f).w]
    rfl

def eta (X : GroupoidInAlgebraicSpaces C S hS B) : quotientPrestack X ⥤ᵇ quotientStack X :=
  ⟨toQuotientStack X,(isFibredOneMorphism_toQuotientStack X).comp_eq⟩

theorem presents (X : GroupoidInAlgebraicSpaces C S hS B) :
    Presents (BigFppfOver.topology C S hS) (eta X) :=
  ⟨isFiberedInGroupoids_quotientPrestack X,isFiberedInGroupoids_quotientStack X,
    isStack_quotientStack X,isLocallyBijective_toQuotientStack X,
    (covers_iff _ _).mpr (essImage_toQuotientStack X)⟩

def triangle (f : GroupoidInAlgebraicSpaces.Hom X Y) :
    (eta X).toFunctor ⋙ (quotientStackMap f).toFunctor ≅
      (pre f).toFunctor ⋙ (eta Y).toFunctor :=
  quotientMapExtensionUnit f

theorem triangle_vertical (f : GroupoidInAlgebraicSpaces.Hom X Y)
    (x : (quotientPrestack X).obj) :
    (quotientStack Y).p.IsHomLift (𝟙 ((quotientPrestack X).p.obj x)) ((triangle f).hom.app x) :=
  quotientMapExtensionUnit_hom_isHomLift f x

def toProduct (q : GroupoidInAlgebraicSpaces.Hom X Z) (g : GroupoidInAlgebraicSpaces.Hom Y Z) :
    product (pre q) (pre g) ⥤ᵇ product (quotientStackMap q) (quotientStackMap g) :=
  change (i := eta X) (j := eta Z) (k := eta Y)
    (f := pre q) (g := pre g) (f' := quotientStackMap q) (g' := quotientStackMap g)
    (triangle q) (triangle_vertical q) (triangle g) (triangle_vertical g)

theorem presents_toProduct (q : GroupoidInAlgebraicSpaces.Hom X Z)
    (g : GroupoidInAlgebraicSpaces.Hom Y Z) :
    Presents (BigFppfOver.topology C S hS) (toProduct q g) :=
  presents_product (f := pre q) (g := pre g) (f' := quotientStackMap q) (g' := quotientStackMap g)
    (triangle q) (triangle_vertical q) (triangle g) (triangle_vertical g)
    (presents X) (presents Z) (presents Y)

end NcCubic.Paper.RelativeFibre.Descent
