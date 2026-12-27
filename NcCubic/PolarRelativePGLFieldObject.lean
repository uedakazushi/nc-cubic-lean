/- Evaluation at the identity of Spec ℂ identifies the specified
point with the actual cubic in its projective atlas. Conversely all
points of the algebraic stack over Spec ℂ arise in this manner. -/
module
public import NcCubic.PolarRelativeFieldObjects
public import NcCubic.PolarRelativeClosedPoint
public import NcCubic.PolarRelativePGLAlgebraic
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (F : Equation (n+1) ℂ)

open Descent (Model modelObject)
variable (c : Model (quotientStack s.cubic.realization))
    (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)

abbrev sitePoint : h.base.objectSite ⟶ s.cubic.objectSite :=
  schemeSiteMap C s.cubic.base h.base.objects s.cubic.objects (point F hN ≫ baseMap hN)

theorem sitePoint_surjective : Function.Surjective (sitePoint s h) := by
  intro x
  let A := Space.siteToOver C s.cubic.base
  obtain ⟨F,hF⟩ := lift_cubic hN (A.map x)
  exact ⟨F,A.map_injective hF⟩

abbrev fieldObject : c.small.p.Fiber h.base.objectSite :=
  modelObject s.cubic.realization c (T := h.base.objectSite) (sitePoint s h F)

theorem fieldObject_surjective (y : c.small.p.Fiber h.base.objectSite) :
    ∃ F : Equation (n+1) ℂ, Nonempty (fieldObject s h F c ≅ y) := by
  obtain ⟨v,i⟩ := Descent.model_field_objects (K := ℂ) s.cubic.realization
    (Iso.refl _) c y
  obtain ⟨F,rfl⟩ := sitePoint_surjective s h v
  exact ⟨F,i⟩

theorem algebraicPoint_object :
    (c.small.p.twoYonedaEvaluation h.base.objectSite).obj (algebraicPoint s h F c hc).hom.hom =
      fieldObject s h F c := by
  change modelObject s.cubic.realization c (T := h.base.objectSite)
    (𝟙 _ ≫ sitePoint s h F) = _
  rw [Category.id_comp]

theorem algebraicPoint_surjective
    (u : schemeStack.{0,0} C Base s.cubic.base h.base.objectSite ⟶ c.algebraic hc) :
    ∃ F : Equation (n+1) ℂ, Nonempty (algebraicPoint s h F c hc ≅ u) := by
  have := CategoryTheory.Functor.twoYonedaEvaluation_isEquivalence c.small.p c.src h.base.objectSite
  let E := c.small.p.twoYonedaEvaluation h.base.objectSite
  obtain ⟨F,⟨i⟩⟩ := fieldObject_surjective s h c (E.obj u.hom.hom)
  exact ⟨F,⟨Bicategory.InducedBicategory.isoMk (Bicategory.InducedBicategory.isoMk
    (E.preimageIso (eqToIso (algebraicPoint_object s h F c hc) ≪≫ i)))⟩⟩

end Projective
end NcCubic.Paper.RelativeFibre
