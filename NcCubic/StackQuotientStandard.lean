/- Agreement of the all-space topology with Stacks 04Y8 in the
universe of ordinary categories fibred in groupoids. -/
module
public import NcCubic.StackQuotientTransport
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsTopology

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Tests
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
universe v t
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
  (X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS))
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}

theorem onPoints_eq (a : (fibredCategory B S hS F).val ⥤ᵇ X.val) :
    onPoints X.property a = spacePointMap B S hS F X a := by
  funext z
  obtain ⟨p,rfl⟩ := Quot.exists_rep z
  rw [onPoints_apply,spacePointMap_class]
  rfl

theorem topology_eq : topology X.property = Stack.pointTopology B S hS X := by
  apply TopologicalSpace.ext
  funext D
  apply propext
  rw [open_iff,Stack.isOpen_pointTopology_iff]
  constructor
  · rintro h ⟨⟨F,hF⟩,a⟩
    rw [← onPoints_eq]
    exact h ⟨⟨F,hF⟩,a⟩
  · rintro h ⟨⟨F,hF⟩,a⟩
    rw [onPoints_eq]
    exact h ⟨⟨F,hF⟩,a⟩

def standardHomeo {Y : BasedCategory.{v,t} (BigFppfOver B S hS)}
    (hY : Y.p.IsFiberedInGroupoids) (e : BasedCategory.Equivalence X.val Y) :
    @Homeomorph (Stack.points B S hS X.val X.property) (Stack.points B S hS Y hY)
      (Stack.pointTopology B S hS X) (topology hY) := by
  rw [← topology_eq]
  exact homeo X.property hY e

end NcCubic.Paper.StackQuotient.Tests
