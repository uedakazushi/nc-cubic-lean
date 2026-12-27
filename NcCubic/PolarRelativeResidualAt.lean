/- The image of the inclusion of the stabilizer quotient is the
residual gerbe in the precise sense of Stacks 06MT. -/
module
public import NcCubic.PolarRelativeModelResidual
public import NcCubic.PolarRelativeAlgebraicSquare
public import StacksFrontier.AlgebraicGeometry.Stacks.ResidualGerbe
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family
open Descent (Model atlas)
variable {C : BigFppfSite.{0}}

namespace Descent
variable {S : Scheme.{0}} {hS : C.Contains S}
    {X Y : AlgebraicStacks.{0,0} C S hS} (f : X ⟶ Y)

theorem residual_at (hf : f.hom.hom.toFunctor.Full) (hg : f.hom.hom.toFunctor.Faithful)
    (y : Stack.points C S hS Y.val.val Y.val.property) (h : ResidualData f.hom y) :
    IsResidualGerbeAt C S hS Y y (CatFiberedInGroupoids.homFunctor f.hom).essImage := by
  have hi : IsAlgebraicStack.{0,0} C S hS (imageCFG f.hom).val :=
    (isAlgebraicStack_iff_of_equivalence C S hS (imageEquiv f.hom hf hg)).mp X.property
  obtain ⟨T,q,hs,hq,hr,hn⟩ := h.chart
  let u : schemeStack.{0,0} C S hS T ⟶
      fullSubcategoryAlgebraicStack Y (CatFiberedInGroupoids.homFunctor f.hom).essImage hi :=
    Bicategory.InducedBicategory.mkHom q
  exact ⟨h.closed,hi,⟨T,u,hs,hq,hr⟩,⟨T,u,hs,hq,hn⟩,h.point⟩

end Descent

variable {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)
    (b : Model (quotientStack (h.residual F).realization))
    (c : Model (quotientStack h.cubic.realization))

theorem model_residual_at
    (hb : IsAlgebraicStack.{0,0} C Base h.cubic.base b.small)
    (hc : IsAlgebraicStack.{0,0} C Base h.cubic.base c.small) :
    IsResidualGerbeAt C Base h.cubic.base (c.algebraic hc) (h.modelPoint F c)
      (CatFiberedInGroupoids.homFunctor (b.stackLeg c (h.residualMap F) hb hc).hom).essImage :=
  Descent.residual_at (b.stackLeg c (h.residualMap F) hb hc)
    (h.model_residual_full F b c).1 (h.model_residual_full F b c).2
    (h.modelPoint F c) (h.model_residual_data F b c hb)

end Sites
end NcCubic.Paper.RelativeFibre
