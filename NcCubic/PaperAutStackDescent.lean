/-
Descent of morphism properties in the cartesian groupoid square.

The argument uses Tags 04ZN, 045D and 0457. The passage to the square
of fibred categories is adapted from AxiomMath/Stacks, revision
5ed82d14634e8d9576bb844c7bd4e3da66d450e7,
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/
OpenSubgroupoidQuotientStackEtale.lean.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

We work directly with the original object-space fibration and its given
cartesian comparison, then transfer the conclusion to small models.
-/
module

public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparison
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackProjectionRepresentable
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRepresented
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFunctorial
public import StacksFrontier.CategoryTheory.TwoFibreProduct.IsTwoFibreProductOfEquivalence
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Swap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

universe u

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}

section
variable (P : MorphismProperty (AlgebraicSpaces C S hS)) [P.IsStableUnderBaseChange]
  [P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{u, u} C S hS)]

/-- The relative condition on the category of elements follows from
the corresponding test on the represented morphism of spaces. -/
private theorem propAssociated {X Y : AlgebraicSpaces C S hS} (a : X ⟶ Y) (ha : P a) :
    RelativeProperty C S hS P (associatedMap C S hS a.hom).1 := by
  let f := (associatedMap C S hS a.hom).1
  have hr := isRepresentableByAlgebraicSpaces_fibredCategory C S hS
    X.obj Y.obj X.property Y.property f.hom
  refine (hasRelativeProperty_iff_prop_representingMap.{u, u} C S hS
    P f hr X.obj Y.obj X.property Y.property
    (StacksRepresentableCFG.EquivalenceOver.refl _)
    (StacksRepresentableCFG.EquivalenceOver.refl _)).2 ?_
  dsimp only [f]
  rw [representingMap_associatedMap]
  exact ha

private theorem equivalence_down (X : AlgebraicSpaces C S hS) :
    (liftedSpaceDown X).toFunctor.IsEquivalence :=
  (ULiftHom.equiv : (fibredCategory C S hS X.obj).val.obj ≌
    ULiftHom.{u + 1} (fibredCategory C S hS X.obj).val.obj).isEquivalence_inverse

private theorem propLifted {X Y : AlgebraicSpaces C S hS} (a : X ⟶ Y) (ha : P a) :
    RelativeProperty C S hS P
      (Bicategory.InducedBicategory.mkHom (liftedAssociatedMap a) :
        liftedSpace X ⟶ liftedSpace Y) := by
  have hX := equivalence_down X
  have hY := equivalence_down Y
  let f : liftedSpace X ⟶ liftedSpace Y :=
    Bicategory.InducedBicategory.mkHom (liftedAssociatedMap a)
  exact relativeProperty_of_equivalences C S hS P
    f.hom (associatedMap C S hS a.hom).1.hom (liftedSpaceDown X) (liftedSpaceDown Y)
    (Iso.refl _) (propAssociated P a ha)

end

variable {B : AlgebraicSpaces C S hS}
  {G H : GroupoidInAlgebraicSpaces C S hS B} (φ : GroupoidInAlgebraicSpaces.Hom G H)

/-- The map on quotient stacks, in the category of categories fibred in groupoids. -/
abbrev quotientHom : quotientStackCFG C S hS G ⟶ quotientStackCFG C S hS H :=
  Bicategory.InducedBicategory.mkHom (quotientStackMap φ)

/-- Tag 04ZN in the ambient bicategory used for descent. -/
def atlasSquare : Bicategory.TwoCommSq (quotientHom φ) (quotientStackProjectionHom H) where
  pt := liftedObjectSpace G
  fst := quotientStackProjectionHom G
  snd := Bicategory.InducedBicategory.mkHom (liftedAssociatedMap φ.objectsMap)
  iso := Bicategory.InducedBicategory.isoMk
    (BasedNatIso.mkNatIso (functorialityProjectionCellLifted φ)
      (functorialityProjectionCellLifted_isHomLift φ))

def cartesianAtlas (h : (functorialityComparison φ).IsEquivalence) :
    Bicategory.IsTwoFibreProduct (atlasSquare φ) :=
  Bicategory.isTwoFibreProduct_of_isEquivalence_to
    (CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{u, u + 1, u + 1, u + 1} _ _)
    (CatFiberedInGroupoids.preHomTwoFibreProductSquare.{u, u + 1, u + 1, u + 1} _ _
      (atlasSquare φ)) h

/-- A morphism property stable under base change and fppf local on the
target descends along the projection of the target groupoid. -/
theorem relative_quotient (h : (functorialityComparison φ).IsEquivalence)
    (P : MorphismProperty (AlgebraicSpaces C S hS)) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{u, u} C S hS)]
    (ha : P φ.objectsMap) :
    RelativeProperty C S hS P (quotientHom φ) :=
  relativeProperty_of_baseChange.{u, u + 1, u + 1, u} C S hS _ _ _
    P (quotientHom φ) (quotientStackProjectionHom H)
    (atlasSquare φ).swap (Bicategory.isTwoFibreProduct_swap (cartesianAtlas φ h))
    (localEssSurj_quotientStackProjectionHom H) (propLifted P φ.objectsMap ha)

end NcCubic.Paper.AutStack
