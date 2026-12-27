/- Affine finite type on the actual stackifications from arbitrary
algebraic models. A single pair of models suffices for representability,
and the result applies to every scheme test on the original stacks. -/
module
public import NcCubic.PaperAutStackLarge
public import NcCubic.PaperAutStackAffine
public import NcCubic.PaperAutStackModel
public import NcCubic.PaperAutStackTests
public import StacksFrontier.AlgebraicGeometry.Stacks.FaithfulRepresentableUnconditional

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack
open RelativeFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u w

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS} {G H : GroupoidInAlgebraicSpaces C S hS B}
  (φ : GroupoidInAlgebraicSpaces.Hom G H)

/-- Transfer the representability criterion of Tag 04Y5 from a pair of
algebraic models to the original quotient stacks. -/
theorem representable_of_models
    (hG : ∃ X : AlgebraicStacks.{u,w} C S hS,
      Nonempty (StacksRepresentableCFG.EquivalenceOver (quotientStack G).p X.val.val.p))
    (hH : ∃ Y : AlgebraicStacks.{u,w} C S hS,
      Nonempty (StacksRepresentableCFG.EquivalenceOver (quotientStack H).p Y.val.val.p))
    (hf : (quotientStackMap φ).toFunctor.Faithful) :
    Stack.IsRepresentableByAlgebraicSpaces C S hS (quotientStackMap φ) := by
  obtain ⟨X, ⟨a⟩⟩ := hG
  obtain ⟨Y, ⟨b⟩⟩ := hH
  let u := a.symm.toBasedEquivalence
  let v := b.symm.toBasedEquivalence
  apply representable_of_onModels (X := X) (Y := Y) φ u v
  exact AlgebraicStacks.isRepresentableByAlgebraicSpaces_of_faithful C S hS _
    (faithful_onModels (X := X) (Y := Y) φ u v hf)

/-- On the original morphism, the choice of models is immaterial. -/
theorem affine_finite_of_models
    (hG : ∃ X : AlgebraicStacks.{u,w} C S hS,
      Nonempty (StacksRepresentableCFG.EquivalenceOver (quotientStack G).p X.val.val.p))
    (hH : ∃ Y : AlgebraicStacks.{u,w} C S hS,
      Nonempty (StacksRepresentableCFG.EquivalenceOver (quotientStack H).p Y.val.val.p))
    (h : (functorialityComparison φ).IsEquivalence)
    (hf : (quotientStackMap φ).toFunctor.Faithful)
    (ha : Space.IsAffineHom C S hS φ.objectsMap.hom)
    (hl : Space.IsLocallyOfFiniteType C S hS φ.objectsMap.hom) :
    AffineOfFiniteType C S hS (quotientHom φ) :=
  ⟨representable_of_models φ hG hH hf,
    affine_quotient φ h ha, locallyFiniteType_quotient φ h hl⟩

end NcCubic.Paper.AutStack
