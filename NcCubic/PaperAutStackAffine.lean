/-
Descent of affineness along the target projection, using fpqc locality (Tag 041Z).
The affine base-change test is adapted from AxiomMath/Stacks, revision
5ed82d14634e8d9576bb844c7bd4e3da66d450e7,
StacksFrontier/AlgebraicGeometry/Stacks/AffineMorphismConstructionA.lean.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module
public import NcCubic.PaperAutStackDescent
public import StacksFrontier.AlgebraicGeometry.Descent.IndQuasiAffineFpqcSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.CoveringComparison
public import StacksFrontier.AlgebraicGeometry.Stacks.AffineMorphism

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

universe u

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}

variable {B : AlgebraicSpaces C S hS}
  {G H : GroupoidInAlgebraicSpaces C S hS B} (φ : GroupoidInAlgebraicSpaces.Hom G H)

/-- The affine condition on arbitrary scheme-valued base changes. -/
theorem affine_quotient (h : (functorialityComparison φ).IsEquivalence)
    (ha : Space.IsAffineHom C S hS φ.objectsMap.hom) :
    Stack.IsAffineHom C S hS (quotientHom φ) := by
  let P : MorphismProperty (AlgebraicSpaces C S hS) :=
    fun _ _ f => Space.IsAffineHom C S hS f.hom
  have : P.IsStableUnderBaseChange :=
    { of_isPullback sq hf := Space.isAffineHom_hom_of_isPullback sq hf }
  have : P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{u, u} C S hS) :=
    (Space.isLocalAtTarget_isAffineHom_fpqc.{u, u} C S hS).of_le
      (Space.fppfPrecoverage_le_fpqcPrecoverage C S hS)
  exact relative_quotient φ h P ha

end NcCubic.Paper.AutStack
