/- The quotient of the discrete presentation is the actual
associated stack of the represented sheaf. -/
module
public import NcCubic.PolarRelativeDiscrete
public import NcCubic.PolarRelativeRealize
public import NcCubic.PolarRelativeRepresented

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit

variable {C : BigFppfSite.{0}} {U : Over Base}

theorem source_eq_target (U : Over Base) :
    (schemePresentation U).source = (schemePresentation U).target := by
  have h := only_identity U (𝟙 _)
  rw [Category.id_comp] at h
  have e := congrArg (· ≫ (schemePresentation U).target) h
  rw [Category.id_comp,Category.assoc,GroupoidScheme.target_identity,Category.comp_id] at e
  exact e.symm

theorem discrete_arrows (h : Suitable C (schemePresentation U)) :
    Descent.DiscreteArrows h.realization := by
  constructor
  · intro T a b e
    have := source_iso U
    change T.unop ⟶ h.arrowSite at a b
    change a ≫ schemeSiteMap C h.base h.arrows h.objects (schemePresentation U).source =
      b ≫ schemeSiteMap C h.base h.arrows h.objects (schemePresentation U).source at e
    apply (Space.siteToOver C h.base).map_injective
    apply (cancel_mono (schemePresentation U).source).mp
    exact congrArg (Space.siteToOver C h.base).map e
  · intro T r
    change r ≫ schemeSiteMap C h.base h.arrows h.objects (schemePresentation U).source =
      r ≫ schemeSiteMap C h.base h.arrows h.objects (schemePresentation U).target
    rw [source_eq_target]

theorem discrete_stack (h : Suitable C (schemePresentation U)) :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver
      (liftedFibredCategory h.realization.objects).p (quotientStack h.realization).p
      ((liftedFibredCategoryDown h.realization.objects).comp
        (quotientStackProjection h.realization)).toFunctor) :=
  Descent.equiv_projection (discrete_arrows h)

end NcCubic.Paper.RelativeFibre
