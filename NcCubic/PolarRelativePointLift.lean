/- Every complex object of the relative stack is represented
by a genuine cubic and a Poisson tensor on it. This applies to
arbitrary choices of algebraic model and also to 1-morphisms. -/
module
public import NcCubic.PolarRelativePointEval
public import NcCubic.PolarRelativePGLArbitrary

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 465000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN)
open Geometric Descent
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))

variable (ha : IsAlgebraicStack.{0,0} C Base s.cubic.base a.small)

variable (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)

theorem specifiedPair_surjective (hN : 0 < n+1) (z : pt ⟶ Pairs (n+1)) :
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F), specifiedPair F hN x = z := by
  obtain ⟨F,e⟩ := lift_cubic hN (z ≫ forgetPairs (n+1))
  have g : z ≫ forgetPairs (n+1) = 𝟙 pt ≫ point F hN ≫ baseMap hN := by
    rw [Category.id_comp,e]
  exact ⟨F,(projective_fibre F hN).lift z (𝟙 pt) g,
    (projective_fibre F hN).lift_fst z (𝟙 pt) g⟩

theorem pairPoint_surjective (v : h.base.objectSite ⟶ s.pair.objectSite) :
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F), pairPoint s h F x = v := by
  let A := Space.siteToOver C s.pair.base
  obtain ⟨F,x,e⟩ := specifiedPair_surjective hN (A.map v)
  exact ⟨F,x,A.map_injective e⟩

theorem pairObject_surjective (p : a.small.p.Fiber h.base.objectSite) :
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F), Nonempty (pairObject s h F x a ≅ p) := by
  obtain ⟨v,i⟩ := Descent.model_field_objects (K := ℂ) s.pair.realization (Iso.refl _) a p
  obtain ⟨F,x,rfl⟩ := pairPoint_surjective s h v
  exact ⟨F,x,i⟩

theorem pairMorphism_surjective
    (u : schemeStack.{0,0} C Base s.cubic.base h.base.objectSite ⟶ a.algebraic ha) :
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F),
      Nonempty (chooseBracket h F x ≫ algebraicInclusion s h F a ha ≅ u) := by
  have := CategoryTheory.Functor.twoYonedaEvaluation_isEquivalence a.small.p a.src h.base.objectSite
  let E := a.small.p.twoYonedaEvaluation h.base.objectSite
  obtain ⟨F,x,⟨i⟩⟩ := pairObject_surjective s h a (E.obj u.hom.hom)
  exact ⟨F,x,⟨Bicategory.InducedBicategory.isoMk (Bicategory.InducedBicategory.isoMk
    (E.preimageIso (eqToIso (inclusion_object s h F x a ha) ≪≫ i)))⟩⟩

structure ComplexRepresentatives : Prop extends ComplexFibres s h a c ha hc where
  pairObjects : ∀ p : a.small.p.Fiber h.base.objectSite,
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F), Nonempty (pairObject s h F x a ≅ p)
  pairMaps : ∀ u : schemeStack.{0,0} C Base s.cubic.base h.base.objectSite ⟶ a.algebraic ha,
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F),
      Nonempty (chooseBracket h F x ≫ algebraicInclusion s h F a ha ≅ u)

theorem complex_representatives : ComplexRepresentatives s h a c ha hc :=
  ⟨complex_fibres s h a c ha hc,pairObject_surjective s h a,pairMorphism_surjective s h a ha⟩

end Projective
end NcCubic.Paper.RelativeFibre
