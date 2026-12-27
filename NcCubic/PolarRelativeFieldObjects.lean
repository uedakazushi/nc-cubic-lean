/- A stack object over the spectrum of an algebraically closed
field is already presented by an object of the pointwise groupoid.
The same holds after any change of model. -/
module
public import NcCubic.PolarRelativeClosedSieve
public import NcCubic.PolarRelativePoints
public import NcCubic.PolarRelativeReindex
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.IsomorphismSheaf
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberComp

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 245000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


open CategoryTheory.Functor
variable {K : Type} [Field K] [IsAlgClosed K] (G : GroupoidInAlgebraicSpaces C S hS B)
    {T : BigFppfOver C S hS} (e : (BigFppfOver.toScheme C S hS).obj T ≅ Spec (.of K))

theorem every_pre (z : (quotientPrestack G).p.Fiber T) :
    ∃ v : G.objects.obj.obj (op T), (fiberFunctorOfCompEq (eta G).w T).obj z =
      (pointwiseToQuotientStackFiber G T).obj v := by
  obtain ⟨z,rfl⟩ := z
  exact ⟨sectionAt z,rfl⟩

include e in
theorem field_objects (y : (quotientStack G).p.Fiber T) :
    ∃ v : G.objects.obj.obj (op T), Nonempty ((pointwiseToQuotientStackFiber G T).obj v ≅ y) := by
  obtain ⟨R,hR,h⟩ := (covers_iff _ _).mp (presents G).objects T y
  obtain ⟨z,⟨u⟩⟩ := h (mem_id e hR)
  obtain ⟨v,hv⟩ := every_pre G z
  exact ⟨v,⟨eqToIso hv.symm ≪≫ u ≪≫ pullbackFiberIdIso y⟩⟩

variable (m : Model (quotientStack G))

abbrev modelObject (v : G.objects.obj.obj (op T)) : m.small.p.Fiber T :=
  (fiberFunctorOfCompEq m.equivBased.inverse.w T).obj
    ((pointwiseToQuotientStackFiber G T).obj v)

include e in
theorem model_field_objects (y : m.small.p.Fiber T) :
    ∃ v : G.objects.obj.obj (op T), Nonempty (modelObject G m v ≅ y) := by
  have := m.src.fiber_isGroupoid T
  let F := fiberFunctorOfCompEq m.equivBased.inverse.w T
  let z := (fiberFunctorOfCompEq m.equivBased.functor.w T).obj y
  obtain ⟨v,⟨i⟩⟩ := field_objects G e z
  let u : F.obj z ⟶ y := ⟨m.equivBased.unitIso.hom.toNatTrans.app y.val,
    m.equivBased.unitIso.hom.isHomLift y.property⟩
  exact ⟨v,⟨F.mapIso i ≪≫ asIso u⟩⟩

end NcCubic.Paper.RelativeFibre.Descent
