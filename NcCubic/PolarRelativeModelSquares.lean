/- The geometric point and residual-gerbe squares are 2-pullbacks
in the bicategory of categories fibred in groupoids, for arbitrary
small models of the quotient stacks. -/
module
public import NcCubic.PolarRelativeModelAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme
open Descent (Square Model onObjects atlas)
attribute [local instance] autGrp ptGrp
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}

namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)
    (a : Model (quotientStack h.pair.realization))
    (c : Model (quotientStack h.cubic.realization))

theorem point_model_square :
    Square (onObjects (realize (h.poisson F) h.pair (schemeToPair F hN).hom) ≫
        atlas h.pair.realization a)
      (onObjects (realize (h.poisson F) h.base (schemeToPoint (ProjectiveAut.Poisson F)).hom))
      (a.mor c h.forgetful)
      (onObjects (realize h.base h.cubic (schemeToCubic F hN).hom) ≫
        atlas h.cubic.realization c) := by
  obtain ⟨hu⟩ := h.point_fibre F
  obtain ⟨e'⟩ := h.pointComparison_second F
  exact Descent.object_square a c
    (realize (h.poisson F) h.pair (schemeToPair F hN).hom)
    (realize (h.poisson F) h.base (schemeToPoint (ProjectiveAut.Poisson F)).hom)
    (realize h.pair h.cubic (RelativeScheme.forget hN).hom)
    (realize h.base h.cubic (schemeToCubic F hN).hom) (h.pointComparison F)
    hu (h.pointComparison_first F) e'

theorem gerbe_model_square (b : Model (quotientStack (h.residual F).realization))
    (d : Model (quotientStack (h.fixed F).realization)) :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN))
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (RelativeScheme.forget hN).hom (gerbeToCubic F hN).hom ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      Square (d.mor a (stackMap (h.fixed F) h.pair i))
        (d.mor b (stackMap (h.fixed F) (h.residual F) p)) (a.mor c h.forgetful)
        (b.mor c (h.residualMap F)) := by
  obtain ⟨i,p,s,hi,hp,hs⟩ := h.gerbe_square F
  exact ⟨i,p,s,hi,hp,Descent.gerbe_square a c b d hs⟩

end Sites
end NcCubic.Paper.RelativeFibre
