/- The realization of a smooth scheme groupoid is a smooth groupoid
of algebraic spaces. The argument is internal to the chosen site. -/
module
public import NcCubic.StackQuotientRealization
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothLocalAtSource
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.SmoothGroupoid

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S}

/-- Smoothness may be checked on the original scheme presentation even
when the chosen representatives of the Yoneda objects differ from it. -/
theorem yoneda_smooth (hS : C.Contains S) {X Y : Over S} (hX : C.Contains X.left)
    (hY : C.Contains Y.left) (f : X ⟶ Y) (hf : Smooth f.left) :
    Space.IsSmooth C S hS (yoneda.map (Space.schemeSiteMap C hS hX hY f)) := by
  let T := BigFppfOver.toScheme C S hS
  let U := Space.schemeSiteObject C hS hX
  let V := Space.schemeSiteObject C hS hY
  let j : U ⟶ V := Space.schemeSiteMap C hS hX hY f
  have : Smooth (T.map j) := hf
  have hu : IsIso (yoneda.preimage (yoneda.obj U).reprW.hom) :=
    (yoneda.preimageIso (yoneda.obj U).reprW).isIso_hom
  have hv : IsIso (yoneda.preimage (yoneda.obj V).reprW.inv) :=
    (yoneda.preimageIso (yoneda.obj V).reprW).isIso_inv
  apply (Space.holdsOnEveryEtaleChart_iff_representable (B := C) (S := S) (hS := hS)
    (P := @Smooth) Smooth.isEtaleLocalOnSourceAndTarget (yoneda.map j)).mpr
  rw [Functor.preimage_comp,Functor.preimage_comp,Functor.preimage_map,Functor.map_comp,
    Functor.map_comp]
  infer_instance

theorem Suitable.smooth (h : Suitable C G) (hs : Smooth G.source.left) :
    GroupoidInAlgebraicSpaces.IsSmooth C S h.base h.realization :=
  ⟨yoneda_smooth h.base h.arrows h.objects G.source hs,
    yoneda_smooth h.base h.arrows h.objects G.target (smooth_target G hs)⟩

end NcCubic.Paper.StackQuotient
