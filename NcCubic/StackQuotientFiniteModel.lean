/- The large fppf stackification and its algebraic models.
Finite type is tested on every such model. Existence of a model
is a separate conjunct, so this criterion cannot hold vacuously. -/
module
public import NcCubic.PaperAutStackChart
public import NcCubic.StackQuotientStandard
public import NcCubic.StackQuotientHomeo

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Suitable
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (H : Suitable C G)

def HasModel : Prop :=
  ∃ X : AlgebraicStacks.{0,0} C S H.base,
    Nonempty (StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p)

def FiniteModels : Prop :=
  ∀ (X : AlgebraicStacks.{0,0} C S H.base)
    (_ : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p),
    AlgebraicStacks.IsFiniteType C S H.base (structureMorphism C S H.base X)

def FiniteTypeDM : Prop := H.DM ∧ H.HasModel ∧ H.FiniteModels

theorem finite_models (hs : Smooth G.source.left)
    (hf : LocallyOfFiniteType G.objects.hom ∧ QuasiCompact G.objects.hom) :
    H.FiniteModels :=
  fun X e => AutStack.finiteType_of_quotient H X e hs hf

attribute [local instance] pointTopology

def pointsOfModel (X : AlgebraicStacks.{0,0} C S H.base)
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p) :
    @Homeomorph (Stack.points C S H.base X.val.val X.val.property) H.points
      (Stack.pointTopology C S H.base X.val) H.pointTopology :=
  Tests.standardHomeo X.val H.fibred e.symm.toBasedEquivalence

end NcCubic.Paper.StackQuotient.Suitable
