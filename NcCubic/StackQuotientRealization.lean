/- Realize the groupoid on the given big fppf site. Under the canonical
bijections, the two maps of field-valued point classes are precisely
the two maps on the underlying topological spaces of schemes. -/
module
public import NcCubic.StackQuotientOrbit
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresentable

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (h : Suitable C G)
namespace Suitable

abbrev realization := G.realization C h.base h.objects h.arrows h.pairs
abbrev objectSite := schemeSiteObject C h.base h.objects
abbrev arrowSite := schemeSiteObject C h.base h.arrows
abbrev Obj := Space.points C S h.base h.realization.objects.obj
abbrev Arr := Space.points C S h.base h.realization.arrows.obj

def objEquiv : h.Obj ≃ G.objects.left :=
  Space.pointsEquivScheme C S h.base h.objectSite
def arrEquiv : h.Arr ≃ G.arrows.left :=
  Space.pointsEquivScheme C S h.base h.arrowSite

def src : h.Arr → h.Obj :=
  Space.pointsMap C S h.base _ h.realization.source.hom
def tgt : h.Arr → h.Obj :=
  Space.pointsMap C S h.base _ h.realization.target.hom

theorem source_point (z : h.Arr) :
    h.objEquiv (h.src z) = G.source.left (h.arrEquiv z) :=
  Space.pointsToScheme_pointsMap_yoneda C S h.base (schemeSiteMap C h.base h.arrows h.objects G.source) z

theorem target_point (z : h.Arr) :
    h.objEquiv (h.tgt z) = G.target.left (h.arrEquiv z) :=
  Space.pointsToScheme_pointsMap_yoneda C S h.base (schemeSiteMap C h.base h.arrows h.objects G.target) z

theorem proj_eq_iff (x y : h.Obj) :
    proj G (h.objEquiv x) = proj G (h.objEquiv y) ↔ ∃ z : h.Arr, h.src z = x ∧ h.tgt z = y := by
  rw [proj_eq]
  constructor
  · rintro ⟨z,hx,hy⟩
    obtain ⟨w,rfl⟩ := h.arrEquiv.surjective z
    exact ⟨w,h.objEquiv.injective ((h.source_point w).trans hx),
      h.objEquiv.injective ((h.target_point w).trans hy)⟩
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨_,(h.source_point z).symm,(h.target_point z).symm⟩

attribute [local instance] Space.pointTopology

def objHomeo : h.Obj ≃ₜ G.objects.left :=
  h.objEquiv.toHomeomorphOfContinuousOpen
    (by
      apply continuous_def.mpr
      intro U hU
      apply (Space.isOpen_pointTopology_yoneda_iff_isOpen_image C S h.base h.objectSite _).mpr
      change IsOpen (h.objEquiv '' (h.objEquiv ⁻¹' U))
      rwa [h.objEquiv.image_preimage])
    (fun U hU => (Space.isOpen_pointTopology_yoneda_iff_isOpen_image C S h.base h.objectSite U).mp hU)

end Suitable
end NcCubic.Paper.StackQuotient
