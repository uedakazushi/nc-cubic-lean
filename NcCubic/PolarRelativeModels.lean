/- Invariance of the point and gerbe fibres under a change of
models of the quotient stacks. In particular the scheme fibre can
be read literally as the category of elements, with unlifted homs. -/
module
public import NcCubic.PolarRelativeCorners
public import NcCubic.PolarRelativeFibres
public import StacksFrontier.CategoryTheory.Sites.Stack.Transport.UliftHomStack

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family StacksRepresentableCFG
open Descent (Model)
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}

def schemeModel {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} (X : GroupoidInAlgebraicSpaces C S hS B) :
    Model (liftedFibredCategory X.objects) where
  small := (fibredCategory C S hS X.objects.obj).val
  equiv := CategoryTheory.Functor.equivalenceOver_uliftHom
    (fibredCategory C S hS X.objects.obj).val.p
  src := (fibredCategory C S hS X.objects.obj).property
  tgt := Descent.represented_fibred X

namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)
    (a : Model (quotientStack h.pair.realization))
    (c : Model (quotientStack h.cubic.realization))

theorem point_model :
    Nonempty (StacksRepresentableCFG.EquivalenceOver
      (fibredCategory C Base h.cubic.base (h.poisson F).realization.objects.obj).val.p
      (Model.smallProduct a (schemeModel h.base.realization) c
        h.forgetful (h.geometricPoint F)).p) := by
  obtain ⟨e⟩ := h.point_fibre F
  exact Model.transfer a (schemeModel h.base.realization) c
    (schemeModel (h.poisson F).realization) h.forgetful (h.geometricPoint F)
    (h.pointComparison F) e

theorem gerbe_model (b : Model (quotientStack (h.residual F).realization))
    (d : Model (quotientStack (h.fixed F).realization)) :
    Nonempty (StacksRepresentableCFG.EquivalenceOver d.small.p
      (Model.smallProduct a b c h.forgetful (h.residualMap F)).p) := by
  obtain ⟨j,⟨e⟩⟩ := h.gerbe_fibre F
  exact Model.transfer a b c d h.forgetful (h.residualMap F) j e

end Sites
end NcCubic.Paper.RelativeFibre
