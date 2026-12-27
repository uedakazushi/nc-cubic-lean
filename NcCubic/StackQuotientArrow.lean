/- Full faithfulness of the prestack in its stackification turns
an arrow between representatives into a point of the relation space.
The field extension in the base of the arrow need not be an identity. -/
module
public import NcCubic.StackQuotientDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.PresentationFullyFaithful

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.FieldChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor AlgebraicGeometry.Stack
open Opposite
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {A : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS A)

theorem arrow {p q : Test G} (a : (present G p).obj ⟶ (present G q).obj) :
    ∃ r : arrowPoints G,
      source G r = p.class C S hS _ ∧ target G r = q.class C S hS _ := by
  let f : view G p ⟶ view G q :=
    (fullyFaithfulPointwiseToQuotientStack G).preimage a
  let t := G.toGroupoidInFunctors.evaluationArrowEquiv (op p.siteObject) _ _ f.fiber
  let r : Space.FieldValuedPoint C S hS G.arrows.obj :=
    ⟨p.carrier,p.contained,p.toBase,t.1⟩
  refine ⟨r.class C S hS _,?_,?_⟩
  · let u := Space.FieldValuedPoint.map C S hS _ G.source.hom r
    refine Space.FieldValuedPoint.class_eq_class_of_hasCommonExtension C S hS _ (p := u)
      ⟨u,Space.FieldValuedPoint.dominates_refl C S hS _ u,𝟙 _,?_⟩
    change G.objects.obj.map (𝟙 p.siteObject).op p.value =
      G.source.hom.app (op p.siteObject) t.1
    rw [op_id,G.objects.obj.map_id]
    exact t.2.1.symm
  · let v := Space.FieldValuedPoint.map C S hS _ G.target.hom r
    refine Space.FieldValuedPoint.class_eq_class_of_hasCommonExtension C S hS _ (p := v)
      ⟨v,Space.FieldValuedPoint.dominates_refl C S hS _ v,f.base,?_⟩
    exact t.2.2.symm

/-- Two points with equal images admit a common representative which
maps to each of them by an arrow. -/
theorem common {x y : atlasPoints G} (he : descend G x = descend G y) :
    ∃ a b : arrowPoints G, source G a = source G b ∧ target G a = x ∧ target G b = y := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep x
  obtain ⟨q,rfl⟩ := Quot.exists_rep y
  obtain ⟨z,⟨a⟩,⟨b⟩⟩ := (class_eq_class_iff_hasCommonExtension C S hS _ _
    (present G p) (present G q)).mp he
  obtain ⟨r,⟨c⟩⟩ := cover G z
  obtain ⟨s,hs,hx⟩ := arrow G (p := r) (q := p) (c ≫ a)
  obtain ⟨t,ht,hy⟩ := arrow G (p := r) (q := q) (c ≫ b)
  exact ⟨s,t,hs.trans ht.symm,hx,hy⟩

end NcCubic.Paper.StackQuotient.FieldChart
