/- A smooth surjective scheme atlas of every algebraic model of a
smooth quotient. It has the original object scheme as domain, so it
retains reducedness and the measured dimension of each rank stratum. -/
module
public import NcCubic.StackQuotientFiniteModel
public import NcCubic.PolarRelativeSchemeAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Stacks.Groupoids
open StackQuotient StackQuotient.Charts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (H : Suitable C G)
    (X : AlgebraicStacks.{0,0} C S H.base)
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p)

abbrev presentation : schemeStack.{0,0} C S H.base H.objectSite ⟶ X :=
  Bicategory.InducedBicategory.mkHom (fromScheme H.objectSite (atlas H (X := X.val) e))

theorem surjective :
    Stack.IsSurjective C S H.base (presentation H X e) := by
  let a := atlas H (X := X.val) e
  have hr := fromScheme_representable H.objectSite a (represented_dom H X.property a)
  exact (pointsMap_surjective_iff_isRelativelySurjective.{0,0,0} C S H.base
    (presentation H X e) hr).mpr
    (fromScheme_property H.objectSite a _ (atlas_surjective H e))

theorem smooth (hs : Smooth G.source.left) :
    Stack.HasPropertyOnSomeSmoothDiagram C S H.base
      (fun _ _ h => Space.IsSmooth C S H.base h) (presentation H X e).hom :=
  RelativeFibre.Descent.smooth_fromScheme H.objectSite (atlas H (X := X.val) e)
    (atlas_smooth H e X.property hs)

include e in
theorem property (hs : Smooth G.source.left)
    (P : Scheme.{0} → Prop) (hp : P G.objects.left) :
    ∃ (U : BigFppfOver C S H.base) (f : schemeStack.{0,0} C S H.base U ⟶ X),
      Stack.IsSurjective C S H.base f ∧
      Stack.HasPropertyOnSomeSmoothDiagram C S H.base
        (fun _ _ h => Space.IsSmooth C S H.base h) f.hom ∧
      P ((BigFppfOver.toScheme C S H.base).obj U) :=
  ⟨H.objectSite,presentation H X e,surjective H X e,smooth H X e hs,hp⟩

end NcCubic.Paper.RelativePGL.Stratum
