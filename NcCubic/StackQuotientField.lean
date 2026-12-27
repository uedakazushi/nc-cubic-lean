/- A representative of a stack point lifts to an actual object of the
groupoid after a field extension. We retain the arrow to the given
representative so two such arrows may be compared over one field. -/
module
public import NcCubic.StackQuotientActual
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackProjection
public import StacksFrontier.AlgebraicGeometry.Stacks.GerbeSurjective

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.FieldChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor AlgebraicGeometry.Stack
open Opposite
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {A : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS A)

abbrev Test := Space.FieldValuedPoint C S hS G.objects.obj
abbrev Object := Stack.FieldValuedPoint C S hS (quotientStack G)
abbrev Point := Stack.points C S hS (quotientStack G) (isFiberedInGroupoids_quotientStack G)
abbrev raw := (presheafOfGroupoids (evaluationGroupoidFunctor G.toGroupoidInFunctors)).obj

def view (x : Test G) : raw G := ⟨x.siteObject, x.value⟩

def present (x : Test G) : Object G where
  carrier := x.carrier
  field := x.field
  base := x.siteObject
  isSpec := Iso.refl _
  obj := (pointwiseToQuotientStack G).obj (view G x)
  «over» := (BasedFunctor.w_obj (quotientStackProjection G)
    ⟨x.siteObject, Discrete.mk x.value⟩)

theorem cover (x : Object G) : ∃ r : Test G, Nonempty ((present G r).obj ⟶ x.obj) := by
  let y : (quotientStack G).p.Fiber x.base := ⟨x.obj,x.over⟩
  obtain ⟨R,hR,hcov⟩ := essImage_toQuotientStack G x.base y
  obtain ⟨V,g,⟨K,hK,⟨e⟩⟩,hg⟩ := exists_isFieldObject_arrow_of_mem_topology C S hS
    ⟨x.carrier,x.field,⟨x.isSpec⟩⟩ hR
  let _ : Field K := hK
  obtain ⟨z,⟨i⟩⟩ := hcov hg
  let a : (toQuotientStack G).obj z.1 ⟶ x.obj :=
    Fiber.fiberInclusion.map i.hom ≫ IsPreFibered.pullbackMap y.2 g
  let q : Stack.FieldValuedPoint C S hS (quotientPrestack G) :=
    ⟨K,V,e,z.1,z.2⟩
  obtain ⟨h,m,⟨f⟩⟩ := q.exists_contains_toBase_hom_base
  let b := f ≫ eqToHom q.over.symm
  let w : raw G := (quotientPrestackEquivalence G).inverse.obj z.1
  let r : Test G := ⟨K,h,m,G.objects.obj.map b.op w.fiber⟩
  let l : view G r ⟶ w := ⟨b,𝟙 _⟩
  exact ⟨r,⟨(pointwiseToQuotientStack G).map l ≫ a⟩⟩

end NcCubic.Paper.StackQuotient.FieldChart
