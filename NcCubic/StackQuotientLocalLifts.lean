/- A local lift to the canonical atlas persists under change of the
model of the quotient. The lifted morphism lies over the same arrow. -/
module
public import NcCubic.StackQuotientCorners
public import NcCubic.StackQuotientLocal

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open StacksRepresentableCFG TwoFibreProductOver
variable {B : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS B)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (e : StacksRepresentableCFG.EquivalenceOver (quotientStack G).p X.val.p)

theorem local_lifts : LocalLifts (projection G e) := by
  intro V y
  let x : (quotientStack G).p.Fiber V :=
    ⟨e.inv.functor.obj y.1,(Functor.congr_obj e.inv.w y.1).trans y.2⟩
  obtain ⟨R,hR,h⟩ := FieldChart.local_lift G x
  refine ⟨R,hR,?_⟩
  intro U k hk
  obtain ⟨r,i,hi⟩ := h k hk
  let g : (quotientStack G) ⥤ᵇ X.val := ⟨e.hom.functor,e.hom.w⟩
  have hi' : X.val.p.IsHomLift k (g.map i) := BasedFunctor.preserves_isHomLift g k i
  have hj := e.isHomLift_counitIso_hom_app y.1
  exact ⟨⟨U,Discrete.mk r⟩,g.map i ≫ e.counitIso.hom.app y.1,
    CategoryTheory.IsHomLift.comp_lift_id_right' _ k (g.map i) (X.val.p.obj y.1) (e.counitIso.hom.app y.1)⟩

end NcCubic.Paper.StackQuotient.Charts
