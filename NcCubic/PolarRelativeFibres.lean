/- The two fibres of the relative quotient stack. Over a specified
equation the comparison is an equivalence with the represented
Poisson scheme. Over the gerbe the comparison gives the quotient by
the projective automorphism group with its prescribed action. -/
module
public import NcCubic.PolarRelativeDiscreteSite
public import NcCubic.PolarRelativeSites
public import NcCubic.PolarRelativeProduct
public import NcCubic.PolarRelativeObjectComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme Family
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp

variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}

namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)

abbrev forgetful := stackMap h.pair h.cubic (RelativeScheme.forget hN).hom

abbrev geometricPoint :=
  Descent.fromObject (realize h.base h.cubic (schemeToCubic F hN).hom)

abbrev overPoint := Descent.product h.forgetful (h.geometricPoint F)

def pointComparison :
    liftedFibredCategory (h.poisson F).realization.objects ⥤ᵇ h.overPoint F :=
  (squares (h.poisson F) h.pair h.base h.cubic (point_cartesian F hN)).objectComparison
    (discrete_arrows h.base)

theorem point_fibre :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver
      (liftedFibredCategory (h.poisson F).realization.objects).p
      (h.overPoint F).p (h.pointComparison F).toFunctor) :=
  (squares (h.poisson F) h.pair h.base h.cubic (point_cartesian F hN)).object_equiv
    (discrete_arrows h.base) (discrete_arrows (h.poisson F))
    (realize_source h.pair h.cubic (RelativeScheme.forget hN).hom (RelativeScheme.forget_pullback hN))

theorem geometricPoint_eq :
    (h.geometricPoint F).toFunctor =
      (liftedFibredCategoryDown h.base.realization.objects).toFunctor ⋙
        (objectSpaceMap (realize h.base h.cubic (schemeToCubic F hN).hom)).toFunctor ⋙
          (quotientStackProjection h.cubic.realization).toFunctor :=
  Descent.fromObject_eq (realize h.base h.cubic (schemeToCubic F hN).hom)

theorem pointComparison_first :
    (h.pointComparison F).toFunctor ⋙ (Descent.first h.forgetful (h.geometricPoint F)).toFunctor =
      (Descent.fromObject (realize (h.poisson F) h.pair (schemeToPair F hN).hom)).toFunctor :=
  (squares (h.poisson F) h.pair h.base h.cubic (point_cartesian F hN)).object_first
    (discrete_arrows h.base)

abbrev residualMap :=
  stackMap (h.residual F) h.cubic (gerbeToCubic F hN).hom

abbrev overGerbe := Descent.product h.forgetful (h.residualMap F)

theorem gerbe_comparison :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN))
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F))
      (s : Cartesian i p (RelativeScheme.forget hN).hom (gerbeToCubic F hN).hom),
      FullyFaithful i ∧ SourceCartesian p ∧
      Descent.Identifies (Descent.eta (h.fixed F).realization)
        (comparison (h.fixed F) h.pair (h.residual F) h.cubic s) := by
  obtain ⟨i,p,s,hi,hp⟩ := presentation_cartesian F hN
  exact ⟨i,p,s,hi,hp,stack_pullback (h.fixed F) h.pair (h.residual F) h.cubic s
    (RelativeScheme.forget_pullback hN)⟩

theorem gerbe_fibre :
    ∃ e : quotientStack (h.fixed F).realization ⥤ᵇ h.overGerbe F,
      Nonempty (CategoryTheory.Functor.IsEquivalenceOver
        (quotientStack (h.fixed F).realization).p (h.overGerbe F).p e.toFunctor) := by
  obtain ⟨_,_,_,_,_,e,he,-⟩ := h.gerbe_comparison F
  exact ⟨e,he⟩

end Sites
end NcCubic.Paper.RelativeFibre
