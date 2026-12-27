/- On the actual stackification, the topology tested by all maps
from algebraic spaces is canonically the orbit topology. -/
module
public import NcCubic.StackQuotientOpen
public import NcCubic.StackQuotientPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Suitable
open AlgebraicGeometry CategoryTheory Stacks.Groupoids Topology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (h : Suitable C G)

@[instance_reducible] def pointTopology : TopologicalSpace h.points :=
  FieldChart.stackTopology h.realization

attribute [local instance] pointTopology Space.pointTopology

theorem quotient_atlas : IsQuotientMap h.atlas :=
  (FieldChart.quotient h.realization).comp h.objHomeo.symm.isQuotientMap

theorem quotient_orbitMap : IsQuotientMap h.orbitMap :=
  (quotient_proj G).of_comp_isQuotientMap (g := h.orbitMap) h.quotient_atlas

theorem isHomeomorph_orbitMap : IsHomeomorph h.orbitMap :=
  isHomeomorph_iff_isQuotientMap_injective.mpr ⟨h.quotient_orbitMap, h.pointsEquiv.injective⟩

def homeo : Orbit G ≃ₜ h.points := h.isHomeomorph_orbitMap.homeomorph h.orbitMap

theorem homeo_proj (x : G.objects.left) : h.homeo (proj G x) = h.atlas x := rfl

theorem open_atlas (hs : Smooth G.source.left) : IsOpenMap h.atlas :=
  h.homeo.isOpenMap.comp (open_proj G hs)

theorem atlas_chart (hs : Smooth G.source.left) : Chart G h.atlas where
  continuous := h.quotient_atlas.continuous
  openMap := h.open_atlas hs
  onto := h.atlas_onto
  fibres := h.atlas_fibres

end NcCubic.Paper.StackQuotient.Suitable
