/- The topology tested by all space charts is the quotient topology
under the canonical projection. This is independent of smoothness. -/
module
public import NcCubic.StackQuotientTopology
public import NcCubic.StackQuotientFppf
public import NcCubic.StackQuotientLocal
public import NcCubic.StackQuotientDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.FieldChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor AlgebraicGeometry.Stack
open Opposite
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {A : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS A)

attribute [local instance] Space.pointTopology

abbrev stackTopology : TopologicalSpace (Point G) :=
  Tests.topology (isFiberedInGroupoids_quotientStack G)

theorem descend_eq : descend G = Tests.onPoints (isFiberedInGroupoids_quotientStack G)
    (quotientStackProjection G) := by
  funext x
  obtain ⟨p,rfl⟩ := Quot.exists_rep x
  rfl

theorem continuous_descend :
    @Continuous _ _ (Space.pointTopology C S hS G.objects.obj) (stackTopology G) (descend G) := by
  rw [descend_eq]
  exact Tests.continuous _ _ G.objects.property

theorem open_of_preimage (D : Set (Point G)) (hD : IsOpen (descend G ⁻¹' D)) :
    @IsOpen _ (stackTopology G) D := by
  let h := isFiberedInGroupoids_quotientStack G
  apply Tests.open_of_tests h D
  intro c U s
  obtain ⟨R,hR,hcov⟩ := local_lift G (Tests.sectionAt c.2 s)
  apply Tests.open_of_cover hR
  intro V f hf
  obtain ⟨r,i,hi⟩ := hcov f hf
  rw [← Set.preimage_comp, Tests.compare h c.2 (quotientStackProjection G) f i hi,
      Tests.evaluate, ← descend_eq, Set.preimage_comp]
  exact hD.preimage (Space.continuous_pointsMap C S hS _)

theorem quotient :
    @Topology.IsQuotientMap _ _ (Space.pointTopology C S hS G.objects.obj) (stackTopology G)
      (descend G) := by
  let _ := stackTopology G
  exact ⟨.of_isOpen_preimage_iff_isOpen fun D =>
    ⟨open_of_preimage G D,fun h => h.preimage (continuous_descend G)⟩,onto G⟩

end NcCubic.Paper.StackQuotient.FieldChart
