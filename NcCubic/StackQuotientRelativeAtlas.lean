/- Properties of the canonical projection descend from the source.
This works on any small model of the fppf quotient. -/
module
public import NcCubic.StackQuotientLocalLifts
public import NcCubic.StackQuotientSelfIntersection
public import NcCubic.StackQuotientSliceProperty
public import NcCubic.StackQuotientSmooth
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeSmooth
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableFromAlgebraicSpaces
public import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveOnObjectsRelative

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open Stacks.Groupoids
variable {G : GroupoidScheme S} (H : Suitable C G)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S H.base)}
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.p)

abbrev atlas : fibredCategory C S H.base (yoneda.obj H.objectSite) ⟶ X :=
  projection H.realization e

theorem atlas_property (P : MorphismProperty (AlgebraicSpaces C S H.base))
    [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{0,0} C S H.base)]
    (h : P (map (Slice.source H))) :
    RelativeProperty C S H.base P (atlas H e) := by
  obtain ⟨α,⟨hα⟩⟩ := self_intersection H.realization e
  exact relativeProperty_of_baseChange.{0,0,1,0} C S H.base _ _ _ P _ (atlas H e)
    _ hα (local_lifts H.realization e) (check_map (Slice.source H) P h)

theorem represented_dom (hX : IsAlgebraicStack.{0,0} C S H.base X.val)
    {U : BigFppfOver C S H.base} (π : fibredCategory C S H.base (yoneda.obj U) ⟶ X) :
    Stack.IsRepresentableByAlgebraicSpaces C S H.base π.hom :=
  isRepresentableByAlgebraicSpaces_of_isAlgebraicStack C S H.base hX
    (isRepresentableByAlgebraicSpace_fibredCategory C S H.base _ (space U).property) π

theorem atlas_smooth (hX : IsAlgebraicStack.{0,0} C S H.base X.val)
    (hs : Smooth G.source.left) :
    IsRelativelySmooth C S H.base (atlas H e) :=
  ⟨represented_dom H hX (atlas H e),
    atlas_property H e (Space.smoothMorphismProperty C S H.base) (H.smooth hs).1⟩

theorem source_surjective : Surjective G.source.left := by
  constructor
  intro y
  exact ⟨G.identity.left y,by
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,G.source_identity]
    rfl⟩

theorem atlas_surjective :
    RelativeProperty C S H.base (Space.surjectiveMorphismProperty C S H.base) (atlas H e) :=
  atlas_property H e _ (Space.isSurjective_yoneda_map C S H.base (Slice.source H)
    (source_surjective (G := G)))

theorem atlas_surjective_objects (hX : IsAlgebraicStack.{0,0} C S H.base X.val) :
    IsSurjectiveOnObjects C S H.base
      (fibredCategory C S H.base (yoneda.obj H.objectSite)).val.p X.val.p (atlas H e).hom.toFunctor :=
  (isSurjectiveOnObjects_iff_isRelativelySurjective.{0,0,1,0} C S H.base (atlas H e)
    (represented_dom H hX (atlas H e))).mpr (atlas_surjective H e)

end NcCubic.Paper.StackQuotient.Charts
