/- The tests on the represented morphism for the upper edge of the
atlas square. The representatives chosen for the Yoneda objects may
differ from the original objects of the big fppf site. -/
module
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineHomTfae
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {U V : BigFppfOver C S hS} (j : U ⟶ V)

theorem affine_yoneda
    (hj : IsAffineHom ((BigFppfOver.toScheme C S hS).map j)) :
    Space.IsAffineHom C S hS (yoneda.map j) :=
  Space.isAffineHom_of_presheaf
    ((Space.presheaf_yoneda_map_iff C S hS isAffineHom_isStableUnderBaseChange j).2 hj)

theorem locallyFiniteType_yoneda
    (hj : LocallyOfFiniteType ((BigFppfOver.toScheme C S hS).map j)) :
    Space.IsLocallyOfFiniteType C S hS (yoneda.map j) := by
  have hu : IsIso (yoneda.preimage (yoneda.obj U).reprW.hom) :=
    (yoneda.preimageIso (yoneda.obj U).reprW).isIso_hom
  have hv : IsIso (yoneda.preimage (yoneda.obj V).reprW.inv) :=
    (yoneda.preimageIso (yoneda.obj V).reprW).isIso_inv
  apply (Space.holdsOnEveryEtaleChart_iff_representable (B := C) (S := S) (hS := hS)
    (P := @LocallyOfFiniteType) LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    (yoneda.map j)).mpr
  rw [Functor.preimage_comp, Functor.preimage_comp, Functor.preimage_map, Functor.map_comp,
    Functor.map_comp]
  infer_instance

end NcCubic.Paper.AutStack
