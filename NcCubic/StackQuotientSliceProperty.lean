/- Checking a relative property of the slice after pullback to the
scheme atlas. The test is the represented reach map. -/
module
public import NcCubic.StackQuotientPasting
public import NcCubic.StackQuotientSliceSite
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRepresented
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFunctorial
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicSpaceStack
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open Stacks.Groupoids
variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}

abbrev space (U : BigFppfOver C S hS) : AlgebraicSpaces C S hS :=
  ⟨yoneda.obj U,isAlgebraicSpace_yoneda C S hS U⟩

abbrev map {U V : BigFppfOver C S hS} (a : U ⟶ V) : space U ⟶ space V :=
  ObjectProperty.homMk (yoneda.map a)

abbrev represented {U V : BigFppfOver C S hS} (a : U ⟶ V) :=
  (associatedMap C S hS (yoneda.map a)).1

theorem check_map {U V : BigFppfOver C S hS} (f : U ⟶ V)
    (P : MorphismProperty (AlgebraicSpaces C S hS)) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{0,0} C S hS)]
    (hp : P (map f)) : RelativeProperty C S hS P (represented f) := by
  have hrep : Stack.IsRepresentableByAlgebraicSpaces C S hS (represented f).hom :=
    isRepresentableByAlgebraicSpaces_of_isRepresentableByAlgebraicSpace C S hS (represented f)
      (isRepresentableByAlgebraicSpace_fibredCategory C S hS _ (space U).property)
      (isRepresentableByAlgebraicSpace_fibredCategory C S hS _ (space V).property)
  apply (hasRelativeProperty_iff_prop_representingMap.{0,0} C S hS P (represented f)
    hrep _ _ (space U).property (space V).property
    (StacksRepresentableCFG.EquivalenceOver.refl _)
    (StacksRepresentableCFG.EquivalenceOver.refl _)).mpr
  unfold represented
  rwa [representingMap_associatedMap]

variable {R U Z D : BigFppfOver C S hS}
    (s t : R ⟶ U) (π : fibredCategory C S hS (yoneda.obj U) ⟶ X)
    (α : represented s ≫ π ≅ represented t ≫ π)

theorem check_slice (hπ : LocalLifts π)
    (h : Bicategory.IsTwoFibreProduct (relation (yoneda.map s) (yoneda.map t) π α))
    {a : D ⟶ R} {b : D ⟶ Z} {i : Z ⟶ U} (hs : IsPullback a b s i)
    (P : MorphismProperty (AlgebraicSpaces C S hS)) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{0,0} C S hS)]
    (hp : P (map (a ≫ t))) : RelativeProperty C S hS P (represented i ≫ π) := by
  have hh := check_map (a ≫ t) P hp
  unfold represented at hh
  rw [Functor.map_comp] at hh
  exact relative (yoneda.map s) (yoneda.map t) π α hπ h (hs.map yoneda) P hh

theorem surjective_slice (hπ : LocalLifts π)
    (h : Bicategory.IsTwoFibreProduct (relation (yoneda.map s) (yoneda.map t) π α))
    {a : D ⟶ R} {b : D ⟶ Z} {i : Z ⟶ U} (hs : IsPullback a b s i)
    (he : Surjective ((BigFppfOver.toScheme C S hS).map (a ≫ t))) :
    RelativeProperty C S hS (Space.surjectiveMorphismProperty C S hS) (represented i ≫ π) :=
  check_slice s t π α hπ h hs _ (Space.isSurjective_yoneda_map C S hS (a ≫ t) he)

end NcCubic.Paper.StackQuotient.Charts
