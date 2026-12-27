/- The point and residual-gerbe comparisons preserve the given
maps both to the stack of pairs and to the base of the pullback. -/
module
public import NcCubic.PolarRelativeFibres
public import NcCubic.PolarRelativeStackSquare
public import NcCubic.PolarRelativeSecond

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme Family
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp

variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)

theorem pointComparison_second :
    Nonempty ((h.pointComparison F).comp (Descent.second h.forgetful (h.geometricPoint F)) ≅
      liftedAssociatedMap (realize (h.poisson F) h.base (schemeToPoint (Poisson F)).hom).objectsMap) :=
  (squares (h.poisson F) h.pair h.base h.cubic (point_cartesian F hN)).second_iso
    (discrete_arrows h.base)

theorem gerbe_square :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN))
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (RelativeScheme.forget hN).hom (gerbeToCubic F hN).hom ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      Descent.StackSquare (realize (h.fixed F) h.pair i) (realize (h.fixed F) (h.residual F) p)
        (realize h.pair h.cubic (RelativeScheme.forget hN).hom)
        (realize (h.residual F) h.cubic (gerbeToCubic F hN).hom) := by
  obtain ⟨i,p,s,hi,hp⟩ := presentation_cartesian F hN
  exact ⟨i,p,s,hi,hp,(squares (h.fixed F) h.pair (h.residual F) h.cubic s).stack_square
    (realize_source h.pair h.cubic (RelativeScheme.forget hN).hom
      (RelativeScheme.forget_pullback hN))⟩

end Sites
end NcCubic.Paper.RelativeFibre
