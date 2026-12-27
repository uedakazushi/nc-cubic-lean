/- A finite étale source in the scheme presentation gives a
finite étale surjective atlas in each algebraic model. -/
module
public import NcCubic.StackQuotientFiniteAtlas
public import NcCubic.StackQuotientAlgebraicModel
public import NcCubic.PaperRelativePGLReducedAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open Stacks.Groupoids
open RelativePGL.Stratum (presentation)
variable {G : GroupoidScheme S} {H : Suitable C G} (x : AlgebraicModel H)

abbrev canonical : schemeStack.{0,0} C S H.base H.objectSite ⟶ x.obj :=
  presentation H x.obj x.data.equiv.symm

def FiniteEtaleAtlas : Prop :=
  Stack.IsSurjective C S H.base (canonical x) ∧
  Stack.IsRelativelyEtale C S H.base (canonical x).hom ∧
  RelativeProperty C S H.base (finiteMaps C S H.base) (canonical x).hom

theorem atlas_of_finite_etale (hf : IsFinite G.source.left) (he : Etale G.source.left)
    (hl : (finiteMaps C S H.base).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{0,0} C S H.base)) :
    FiniteEtaleAtlas x := by
  let e := x.data.equiv.symm
  let a := atlas H (X := x.obj.val) e
  exact ⟨RelativePGL.Stratum.surjective H x.obj e,
    ⟨fromScheme_representable H.objectSite a (represented_dom H x.algebraic a),
      fromScheme_property H.objectSite a (Space.etaleMorphisms C S H.base)
        (atlas_etale H (X := x.obj.val) e he)⟩,
    fromScheme_property H.objectSite a _ (finite_of_source H (X := x.obj.val) e hf hl)⟩

end NcCubic.Paper.StackQuotient.Charts
