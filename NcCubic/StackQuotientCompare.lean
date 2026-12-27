/- An arrow between the sections defining two tests identifies
their values at every field point over its domain. -/
module
public import NcCubic.StackQuotientTests
public import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Tests
open AlgebraicGeometry AlgebraicGeometry.Stack CategoryTheory Opposite
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
universe v t v' t'
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
  {X : BasedCategory.{v,t} (BigFppfOver B S hS)}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
  (hX : X.p.IsFiberedInGroupoids) (a : (fibredCategory B S hS F).val ⥤ᵇ X)

variable {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
  (b : (fibredCategory B S hS H).val ⥤ᵇ X)

def evaluate {U : BigFppfOver B S hS} (s : F.obj (op U)) :
    Space.points B S hS (yoneda.obj U) → Stack.points B S hS X hX :=
  onPoints hX a ∘ Space.pointsMap B S hS _ (yonedaEquiv.symm s)

theorem compare {U V : BigFppfOver B S hS} {s : F.obj (op U)} {r : H.obj (op V)}
    (f : V ⟶ U) (i : (sectionAt b r).1 ⟶ (sectionAt a s).1) (hi : X.p.IsHomLift f i) :
    evaluate hX a s ∘ Space.pointsMap B S hS _ (yoneda.map f) = evaluate hX b r := by
  funext z
  obtain ⟨p,rfl⟩ := Quot.exists_rep z
  let q := Space.FieldValuedPoint.map B S hS _ (yoneda.map f) p
  obtain ⟨α,hα⟩ := over_section a s q
  obtain ⟨β,hβ⟩ := over_section b r p
  have h₁ : X.p.IsHomLift (p.value ≫ f) α := hα
  have h₂ : X.p.IsHomLift (p.value ≫ f) (β ≫ i) := by infer_instance
  have h₃ := hX.isStronglyCartesian_homLift (p.value ≫ f) α
  let c := CategoryTheory.Functor.IsCartesian.map X.p (p.value ≫ f) α (β ≫ i)
  refine (class_eq_class_iff_hasCommonExtension B S hS X hX
    (image a (Space.FieldValuedPoint.map B S hS _ (yonedaEquiv.symm s) q))
    (image b (Space.FieldValuedPoint.map B S hS _ (yonedaEquiv.symm r) p))).mpr ?_
  exact ⟨_,⟨c⟩,⟨𝟙 _⟩⟩

end NcCubic.Paper.StackQuotient.Tests
