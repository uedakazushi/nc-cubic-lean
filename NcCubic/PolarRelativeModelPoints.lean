/- Full faithfulness and the range on classes of field-valued
points survive a change of quotient-stack models. -/
module
public import NcCubic.PolarRelativeTransfer
public import NcCubic.StackQuotientTransport

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace Model
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {X Y : BasedCategory.{1,1} (BigFppfOver C S hS)}
    (a : Model X) (b : Model Y) (f : X ⥤ᵇ Y)

abbrev points := Stack.points C S hS a.small a.src

def pointEquiv : a.points ≃ Stack.points C S hS X a.tgt :=
  StackQuotient.Tests.equiv a.src a.tgt a.equivBased

abbrev onPoints : a.points → b.points := Stack.pointsMap C S hS _ a.src b.src (a.leg b f)

theorem onPoints_eq (z : a.points) :
    a.onPoints b f z = b.pointEquiv.symm
      (Stack.pointsMap C S hS X a.tgt b.tgt f (a.pointEquiv z)) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  rfl

theorem range_eq :
    Set.range (a.onPoints b f) =
      b.pointEquiv.symm '' Set.range (Stack.pointsMap C S hS X a.tgt b.tgt f) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨_,rfl⟩,(onPoints_eq a b f x).symm⟩
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨a.pointEquiv.symm x,by rw [onPoints_eq,Equiv.apply_symm_apply]⟩

theorem full_faithful (hf : f.toFunctor.Full) (hg : f.toFunctor.Faithful) :
    (a.leg b f).toFunctor.Full ∧ (a.leg b f).toFunctor.Faithful := by
  have : a.equivBased.functor.toFunctor.IsEquivalence :=
    a.equivBased.equiv.isEquivalence_functor
  have : b.equivBased.inverse.toFunctor.IsEquivalence :=
    b.equivBased.equiv.isEquivalence_inverse
  change (a.equivBased.functor.toFunctor ⋙ f.toFunctor ⋙
    b.equivBased.inverse.toFunctor).Full ∧
    (a.equivBased.functor.toFunctor ⋙ f.toFunctor ⋙ b.equivBased.inverse.toFunctor).Faithful
  exact ⟨inferInstance,inferInstance⟩

end Model
end NcCubic.Paper.RelativeFibre.Descent
