/- The class of a scheme-valued chart in an arbitrary small model.
Changing from the slice to the category of elements does not alter
the map from scheme points to stack points. -/
module
public import NcCubic.PolarRelativeSlice
public import NcCubic.PolarRelativeModelPoints
public import NcCubic.StackQuotientPoints
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsTopology

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false


open StackQuotient
open StackQuotient.Charts (via)
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


variable (Y' : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS))
    (e : BasedCategory.Equivalence Y'.val (fibredCategory C S hS W.objects.obj).val)
    (i : GroupoidInAlgebraicSpaces.Hom W X) (a : Model (quotientStack X))

def elementEquiv (W : GroupoidInAlgebraicSpaces C S hS B) :
    Space.points C S hS W.objects.obj ≃
      Stack.points C S hS _ (fibredCategory C S hS W.objects.obj).property :=
  Equiv.ofBijective _ (spacePointMap_id_bijective C S hS W.objects.obj)

theorem element_value (z : Space.points C S hS W.objects.obj) :
    Stack.pointsMap C S hS _ (fibredCategory C S hS W.objects.obj).property
      a.src (onObjects i ≫ atlas X a).hom (elementEquiv W z) =
        a.pointEquiv.symm (FieldChart.descend X (Space.pointsMap C S hS _
          i.toGroupoidHom.mapObjects z)) := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep z
  change Stack.pointsMap _ _ _ _ _ _ _
    (spacePointMap _ _ _ _ _ _ (p.class C S hS W.objects.obj)) = _
  rw [spacePointMap_class]
  rfl

def chartPoints :
    Stack.points C S hS _ Y'.property ≃ Space.points C S hS W.objects.obj :=
  (Tests.equiv Y'.property (fibredCategory C S hS W.objects.obj).property e).trans
    (elementEquiv W).symm

theorem chart_value (z : Stack.points C S hS _ Y'.property) :
    Stack.pointsMap C S hS _ Y'.property a.src
        (via (Y := Y') (X := a.cfg) e (onObjects i ≫ atlas X a)).hom z =
      a.pointEquiv.symm (FieldChart.descend X (Space.pointsMap C S hS _
        i.toGroupoidHom.mapObjects (chartPoints Y' e z))) := by
  rw [← element_value i a]
  unfold chartPoints
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  rfl

end NcCubic.Paper.RelativeFibre.Descent
