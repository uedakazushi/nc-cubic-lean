/- Every map Spec ℂ → Cub has the stated 2-pullback. The chosen
equation presents its value in the fibre and the image on stack
points is exactly the corresponding singleton. -/
module
public import NcCubic.PolarRelativePGLFieldObject
public import NcCubic.PolarRelativePGLPointValue
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CospanReindex

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false


namespace Descent.AlgebraicSquare
open CategoryTheory.Bicategory
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {W X Y Z : AlgebraicStacks.{0,0} C S hS}
    {i : W ⟶ X} {p : W ⟶ Y} {q : X ⟶ Z} {g g' : Y ⟶ Z}

theorem leg (h : AlgebraicSquare i p q g) (e : g ≅ g') : AlgebraicSquare i p q g' := by
  obtain ⟨u,⟨hu⟩⟩ := h
  exact ⟨_,⟨isTwoFibreProduct_reindexSnd e hu⟩⟩

end Descent.AlgebraicSquare

open SchemeOrbit Family RelativeScheme RelativePGL
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN)
open Descent (Model AlgebraicSquare)
variable (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))
    (ha : IsAlgebraicStack.{0,0} C Base s.cubic.base a.small)
    (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)

theorem arbitrary_fibre
    (u : schemeStack.{0,0} C Base s.cubic.base h.base.objectSite ⟶ c.algebraic hc) :
    ∃ F : Equation (n+1) ℂ, Nonempty (algebraicPoint s h F c hc ≅ u) ∧
      Set.range (Stack.pointsMap C Base s.cubic.base _
        (schemeFibredCategory C Base s.cubic.base h.base.objectSite).property
        c.src u.hom.hom) = {modelPoint s F c} ∧
      AlgebraicSquare (algebraicInclusion s h F a ha) (h.structureMap F)
        (a.stackLeg c s.forget ha hc) u := by
  obtain ⟨F,⟨e⟩⟩ := algebraicPoint_surjective s h c hc u
  refine ⟨F,⟨e⟩,?_,(point_algebraic_square s h F a c ha hc).leg e⟩
  have he := Stack.pointsMap_eq_of_basedNatTrans C Base s.cubic.base _
    (schemeFibredCategory C Base s.cubic.base h.base.objectSite).property c.src e.hom.hom.hom
  rw [← he]
  exact point_range s h F c hc

structure ComplexFibres : Prop where
  objects : ∀ y : c.small.p.Fiber h.base.objectSite,
    ∃ F : Equation (n+1) ℂ, Nonempty (fieldObject s h F c ≅ y)
  maps : ∀ (u : schemeStack.{0,0} C Base s.cubic.base h.base.objectSite ⟶ c.algebraic hc),
    ∃ F : Equation (n+1) ℂ, Nonempty (algebraicPoint s h F c hc ≅ u) ∧
      Set.range (Stack.pointsMap C Base s.cubic.base _
        (schemeFibredCategory C Base s.cubic.base h.base.objectSite).property
        c.src u.hom.hom) = {modelPoint s F c} ∧
      AlgebraicSquare (algebraicInclusion s h F a ha) (h.structureMap F)
        (a.stackLeg c s.forget ha hc) u

theorem complex_fibres : ComplexFibres s h a c ha hc :=
  ⟨fieldObject_surjective s h c,arbitrary_fibre s h a c ha hc⟩

end Projective
end NcCubic.Paper.RelativeFibre
