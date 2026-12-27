/- The point of the relative stack used to compute isotropy
is the evaluation of the very inclusion in the fibre square. -/
module
public import NcCubic.PolarRelativePointSite

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 465000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (F : Equation (n+1) ℂ)
open Geometric Descent
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable (x : pt ⟶ Poisson F)
    (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))

variable (ha : IsAlgebraicStack.{0,0} C Base s.cubic.base a.small)

abbrev chooseBracket : schemeStack.{0,0} C Base h.cubic.base h.base.objectSite ⟶
    schemeStack.{0,0} C Base h.cubic.base (h.poisson F).objectSite :=
  Bicategory.InducedBicategory.mkHom (schemeFibredCategoryMap C Base h.cubic.base
    (schemeSiteMap C h.cubic.base h.base.objects (h.poisson F).objects x))

theorem inclusion_object :
    (a.small.p.twoYonedaEvaluation h.base.objectSite).obj
        (chooseBracket h F x ≫ algebraicInclusion s h F a ha).hom.hom =
      pairObject s h F x a := by
  let i := schemeSiteMap C h.cubic.base h.base.objects (h.poisson F).objects x
  let j := schemeSiteMap C s.pair.base (h.poisson F).objects s.pair.objects
    (inclusion F hN ≫ pairMap hN)
  change modelObject s.pair.realization a (T := h.base.objectSite)
    ((𝟙 _ ≫ i) ≫ j) = _
  rw [Category.id_comp]
  rfl

end Projective
end NcCubic.Paper.RelativeFibre
