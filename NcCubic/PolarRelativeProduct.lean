/- Pullback of a quotient stack in the presence of a
source-cartesian map. The identification comes with a vertical
2-cell on the original prestack, preserving both projections. -/
module
public import NcCubic.PolarRelativeRealize
public import NcCubic.PolarRelativeCartesian
public import NcCubic.PolarRelativePreExact

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit

variable {C : BigFppfSite.{0}} {W X Y Z : GroupoidScheme Base}
    (hW : Suitable C W) (hX : Suitable C X) (hY : Suitable C Y) (hZ : Suitable C Z)
    {f : W.Hom X} {p : W.Hom Y} {q : X.Hom Z} {g : Y.Hom Z}

theorem squares (s : Cartesian f p q g) :
    Descent.Squares (realize hW hX f) (realize hW hY p) (realize hX hZ q) (realize hY hZ g) :=
  ⟨yoneda_pullback hW.base hW.objects hX.objects hY.objects hZ.objects _ _ _ _ s.objects,
    yoneda_pullback hW.base hW.arrows hX.arrows hY.arrows hZ.arrows _ _ _ _ s.arrows⟩

abbrev stackMap (q : X.Hom Z) :=
  quotientStackMap (realize hX hZ q)

abbrev stackProduct (q : X.Hom Z) (g : Y.Hom Z) :=
  Descent.product (stackMap hX hZ q) (stackMap hY hZ g)

def comparison (s : Cartesian f p q g) :
    quotientPrestack hW.realization ⥤ᵇ stackProduct hX hY hZ q g :=
  (squares hW hX hY hZ s).strict.compare.comp
    (Descent.toProduct (realize hX hZ q) (realize hY hZ g))

theorem stack_pullback (s : Cartesian f p q g) (hq : SourceCartesian q) :
    Descent.Identifies (Descent.eta hW.realization) (comparison hW hX hY hZ s) :=
  (squares hW hX hY hZ s).identifies (realize_source hX hZ q hq)

end NcCubic.Paper.RelativeFibre
