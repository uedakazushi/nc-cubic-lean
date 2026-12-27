/- Change of universe for Stacks 04Y8. The calculation with the
unit and counit uses the argument of AxiomMath/Stacks (Apache 2.0),
StacksFrontier/AlgebraicGeometry/Stacks/PointsTopology.lean,
revision 5ed82d14634e8d9576bb844c7bd4e3da66d450e7. -/
module
public import NcCubic.StackQuotientTopology

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Tests
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
universe v t v' t'
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
  {X : BasedCategory.{v,t} (BigFppfOver B S hS)}
  {Y : BasedCategory.{v',t'} (BigFppfOver B S hS)}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
  (hX : X.p.IsFiberedInGroupoids) (hY : Y.p.IsFiberedInGroupoids)

theorem functorial (a : (fibredCategory B S hS F).val ⥤ᵇ X) (f : X ⥤ᵇ Y) :
    pointsMap B S hS X hX hY f ∘ onPoints hX a = onPoints hY (a.comp f) := by
  funext z
  obtain ⟨p,rfl⟩ := Quot.exists_rep z
  rfl

theorem continuous_map (f : X ⥤ᵇ Y) :
    @Continuous _ _ (topology hX) (topology hY) (pointsMap B S hS X hX hY f) := by
  let _ := topology hX
  let _ := topology hY
  apply continuous_def.mpr
  intro D hD
  apply (open_iff hX _).mpr
  intro c
  rw [← Set.preimage_comp, functorial]
  exact (open_iff hY D).mp hD ⟨c.1,c.2.comp f⟩

def equiv (e : BasedCategory.Equivalence X Y) :
    Stack.points B S hS X hX ≃ Stack.points B S hS Y hY where
  toFun := pointsMap B S hS X hX hY e.functor
  invFun := pointsMap B S hS Y hY hX e.inverse
  left_inv z := by
    rw [pointsMap_comp, pointsMap_eq_of_basedNatTrans B S hS X hX hX e.unitIso.hom]
    obtain ⟨p,rfl⟩ := Quotient.exists_rep z
    rfl
  right_inv z := by
    rw [pointsMap_comp, pointsMap_eq_of_basedNatTrans B S hS Y hY hY e.counitIso.hom]
    obtain ⟨p,rfl⟩ := Quotient.exists_rep z
    rfl

def homeo (e : BasedCategory.Equivalence X Y) :
    @Homeomorph (Stack.points B S hS X hX) (Stack.points B S hS Y hY)
      (topology hX) (topology hY) :=
  let _ := topology hX
  let _ := topology hY
  ⟨equiv hX hY e, continuous_map hX hY e.functor, continuous_map hY hX e.inverse⟩

end NcCubic.Paper.StackQuotient.Tests
