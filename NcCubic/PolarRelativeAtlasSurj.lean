/- The atlas of every small model is surjective on point classes.
This does not require a smoothness assumption on the groupoid. -/
module
public import NcCubic.PolarRelativeModelAtlas
public import NcCubic.PolarRelativeModelPoints
public import NcCubic.StackQuotientPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

open StackQuotient
theorem atlas_surjective (G : GroupoidInAlgebraicSpaces C S hS B)
    (m : Model (quotientStack G)) :
    Function.Surjective (Stack.pointsMap C S hS _
      (fibredCategory C S hS G.objects.obj).property m.src (atlas G m).hom) := by
  intro z
  obtain ⟨x,hx⟩ := FieldChart.onto G (m.pointEquiv z)
  obtain ⟨p,rfl⟩ := Quot.exists_rep x
  let t := Tests.image (BasedFunctor.id (fibredCategory C S hS G.objects.obj).val) p
  refine ⟨Stack.pointClass C S hS _ _ t,?_⟩
  exact (congrArg m.pointEquiv.symm hx).trans (m.pointEquiv.symm_apply_apply z)

end NcCubic.Paper.RelativeFibre.Descent
