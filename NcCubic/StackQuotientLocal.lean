/- Local sections of the quotient on the original big site. A
section over a test scheme locally lifts to an object-space section
with a comparison arrow above the given covering morphism. -/
module
public import NcCubic.StackQuotientTests

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.FieldChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor AlgebraicGeometry.Stack
open Opposite
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {A : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS A)
open Tests

theorem local_lift {U : BigFppfOver C S hS} (x : (quotientStack G).p.Fiber U) :
    ∃ R ∈ BigFppfOver.topology C S hS U,
      ∀ {V : BigFppfOver C S hS} (f : V ⟶ U), R.arrows f →
        ∃ (r : G.objects.obj.obj (op V))
          (i : (sectionAt (quotientStackProjection G) r).1 ⟶ x.1),
          (quotientStack G).p.IsHomLift f i := by
  obtain ⟨R,hR,hcov⟩ := essImage_toQuotientStack G U x
  refine ⟨R,hR,?_⟩
  intro V f hf
  obtain ⟨z,⟨e⟩⟩ := hcov hf
  have h : ∃ i : (toQuotientStack G).obj z.1 ⟶ x.1, (quotientStack G).p.IsHomLift f i :=
    ⟨Fiber.fiberInclusion.map e.hom ≫ IsPreFibered.pullbackMap x.2 f,
      isHomLift_comp_of_isHomLift_id _ _ _ f e.hom.2
        (by infer_instance : (quotientStack G).p.IsHomLift f (IsPreFibered.pullbackMap x.2 f))⟩
  clear e
  obtain ⟨w,hw⟩ := z
  let a := ULiftHom.objDown.{1,1} w
  change a.base = V at hw
  subst V
  exact ⟨a.fiber,h⟩

end NcCubic.Paper.StackQuotient.FieldChart
