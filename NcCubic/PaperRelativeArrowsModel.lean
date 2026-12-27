/- The fully faithful inclusion of the presentation into each model of
its stackification, on arrows between two possibly different objects. -/
module
public import NcCubic.PolarRelativeFieldObjects
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.PointwiseFibreFullFaithful
public import NcCubic.PaperRelativeSchemeGroupoid
public import NcCubic.StackQuotientRealization
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealizationHom

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open AlgebraicGeometry.Stack RelativeFibre.Descent
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} (X : GroupoidInAlgebraicSpaces C S hS B)
    (m : Model (quotientStack X)) (T : BigFppfOver C S hS)

abbrev present := pointwiseToQuotientStackFiber X T ⋙
  fiberFunctorOfCompEq m.equivBased.inverse.w T

def fullyFaithful : (present X m T).FullyFaithful := by
  have : m.equivBased.inverse.toFunctor.IsEquivalence :=
    m.equivBased.equiv.isEquivalence_inverse
  exact (fullyFaithful_pointwiseToQuotientStackFiber X T).some.comp
    (fullyFaithful_fiberFunctorOfCompEq m.equivBased.inverse.w
      inferInstance inferInstance T).some

abbrev Objects := X.toGroupoidInFunctors.Evaluation (op T)

variable {T} (x y : Objects X T)

def lifted : (modelObject X m (T := T) x ⟶ modelObject X m (T := T) y) ≃ (x ⟶ y) :=
  ((fullyFaithful X m T).homEquiv (X := x) (Y := y)).symm

theorem map_lifted
    (f : modelObject X m (T := T) x ⟶ modelObject X m (T := T) y) :
    (present X m T).map (lifted X m x y f) = f :=
  (lifted X m x y).symm_apply_apply f

theorem lifted_comp {x y z : Objects X T}
    (f : modelObject X m (T := T) x ⟶ modelObject X m (T := T) y)
    (g : modelObject X m (T := T) y ⟶ modelObject X m (T := T) z) :
    lifted X m x z (f ≫ g) = lifted X m x y f ≫ lifted X m y z g := by
  apply (fullyFaithful X m T).map_injective
  rw [Functor.map_comp,map_lifted,map_lifted,map_lifted]

abbrev ArrowSection :=
  { r : X.arrows.obj.obj (op T) //
    X.source.hom.app (op T) r = x ∧ X.target.hom.app (op T) r = y }

def sectionEquiv :
    (modelObject X m (T := T) x ⟶ modelObject X m (T := T) y) ≃ ArrowSection X x y :=
  (lifted X m x y).trans (X.toGroupoidInFunctors.evaluationArrowEquiv (op T) x y)

end NcCubic.Paper.RelativeArrows

/- Resolve an arrow of the quotient as a group element with prescribed
source and target. The comparison remembers composition. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Groupoids
open AlgebraicGeometry.Stack RelativeFibre.Descent
open SchemeOrbit RelativeScheme CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {G U : Over Base} [GrpObj G]
    (a : PointAction G U) (h : StackQuotient.Suitable C a.groupoid)
    {T : BigFppfOver C Base h.base} (x y : T ⟶ h.objectSite)

local notation "A" => Space.siteToOver C h.base

def coordinate (r : ArrowSection h.realization (T := T) x y) :
    {g : (A).obj T ⟶ G // a.act g ((A).map x) = (A).map y} := by
  have hs : (A).map r.val ≫ snd G U = (A).map x := congrArg (A).map r.property.1
  have ht : (A).map r.val ≫ a.target = (A).map y := congrArg (A).map r.property.2
  refine ⟨(A).map r.val ≫ fst G U,?_⟩
  rw [a.target_apply,hs] at ht
  exact ht

omit [GrpObj G] in
private theorem recover {V : Over Base} (r : V ⟶ G ⊗ U) :
    lift (r ≫ fst G U) (r ≫ snd G U) = r := by
  rw [← comp_lift,lift_fst_snd,Category.comp_id]

theorem recover_arrow (r : ArrowSection h.realization (T := T) x y) :
    lift (coordinate a h x y r).val ((A).map x) = (A).map r.val := by
  have hs : (A).map r.val ≫ snd G U = (A).map x := congrArg (A).map r.property.1
  change lift ((A).map r.val ≫ fst G U) ((A).map x) = _
  rw [← hs]
  exact recover _

theorem coordinate_bijective : Function.Bijective (coordinate a h x y) := by
  constructor
  · intro r s e
    apply Subtype.ext
    apply (A).map_injective
    rw [← recover_arrow a h x y r,← recover_arrow a h x y s,e]
  intro g
  obtain ⟨r,hr⟩ := (A).map_surjective (X := T) (Y := h.arrowSite) (lift g.val ((A).map x))
  have hs : (A).map r ≫ snd G U = (A).map x := by rw [hr,lift_snd]
  have ht : (A).map r ≫ a.target = (A).map y := by rw [hr,a.target_lift,g.property]
  let z : ArrowSection h.realization (T := T) x y :=
    ⟨r,(A).map_injective hs,(A).map_injective ht⟩
  refine ⟨z,Subtype.ext ?_⟩
  change (A).map r ≫ fst G U = _
  rw [hr,lift_fst]

variable (m : Model (quotientStack h.realization))

abbrev obj (v : T ⟶ h.objectSite) := modelObject h.realization m (T := T) v

def actionEquiv : (obj a h m x ⟶ obj a h m y) ≃
    {g : (A).obj T ⟶ G // a.act g ((A).map x) = (A).map y} :=
  (sectionEquiv h.realization m (T := T) x y).trans
    (Equiv.ofBijective _ (coordinate_bijective a h x y))

theorem action_comp {x y z : T ⟶ h.objectSite}
    (f : obj a h m x ⟶ obj a h m y) (g : obj a h m y ⟶ obj a h m z) :
    (actionEquiv a h x z m (f ≫ g)).val =
      (actionEquiv a h y z m g).val * (actionEquiv a h x y m f).val := by
  let r := sectionEquiv h.realization m (T := T) x y f
  let s := sectionEquiv h.realization m (T := T) y z g
  have hsr : h.realization.source.hom.app _ s.val = h.realization.target.hom.app _ r.val :=
    s.property.1.trans r.property.2.symm
  have w : (A).map s.val ≫ a.groupoid.source = (A).map r.val ≫ a.groupoid.target :=
    congrArg (A).map hsr
  have he := GroupoidScheme.Hom.yonedaSchemePointEquiv_realization_compose C h.base
    a.groupoid h.objects h.arrows h.pairs (op T) s.val r.val hsr w
  have hc := congrArg (Space.yonedaSchemePointEquiv C h.base h.arrows (op T))
    (h.realization.toGroupoidInFunctors.evaluationArrowEquiv_comp (op T)
      (x := x) (y := y) (z := z) (lifted h.realization m x y f) (lifted h.realization m y z g))
  have hp' := congrArg
    (fun l => Space.yonedaSchemePointEquiv C h.base h.arrows (op T)
        (h.realization.toGroupoidInFunctors.evaluationArrowEquiv (op T) x z l).val)
    (lifted_comp h.realization m (T := T) (x := x) (y := y) (z := z) f g)
  have hp : (A).map (sectionEquiv h.realization m (T := T) x z (f ≫ g)).val =
      a.groupoid.compose ((A).map s.val) ((A).map r.val) w := hp'.trans (hc.trans he)
  change (A).map (sectionEquiv h.realization m (T := T) x z (f ≫ g)).val ≫ fst G U = _
  rw [hp]
  change (pullback.lift _ _ w ≫ a.compose) ≫ fst G U = _
  rw [a.compose_lift,lift_fst]
  rfl

end NcCubic.Paper.RelativeArrows
