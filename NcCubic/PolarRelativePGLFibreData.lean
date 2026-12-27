/- The two geometric fibre statements in the bicategory of
algebraic stacks. The second base change is along the literal
inclusion of a reduced, locally Noetherian single-point substack. -/
module
public import NcCubic.PolarRelativePGLImage
public import NcCubic.PolarRelativePGLPointValue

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
open Descent (Model AlgebraicSquare imageStack)
variable (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))
    (b : Model (quotientStack (h.residual F).realization))
    (d : Model (quotientStack (h.fixed F).realization))
    (ha : IsAlgebraicStack.{0,0} C Base s.cubic.base a.small)
    (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)
    (hb : IsAlgebraicStack.{0,0} C Base s.cubic.base b.small)
    (hd : IsAlgebraicStack.{0,0} C Base s.cubic.base d.small)

structure FibreData : Prop where
  point : AlgebraicSquare (algebraicInclusion s h F a ha) (h.structureMap F)
    (a.stackLeg c s.forget ha hc) (algebraicPoint s h F c hc)
  values : Set.range (Stack.pointsMap C Base s.cubic.base _
    (schemeFibredCategory C Base s.cubic.base h.base.objectSite).property
    c.src (algebraicPoint s h F c hc).hom.hom) = {modelPoint s F c}
  residual : Descent.ResidualData (b.mor c (residualMap s h F)) (modelPoint s F c)
  identified : (toGerbe s h F c b hc hb).hom.hom.toFunctor.IsEquivalence
  gerbe : ∃ (i : d.algebraic hd ⟶ a.algebraic ha) (p : d.algebraic hd ⟶ b.algebraic hb),
    AlgebraicSquare i (p ≫ toGerbe s h F c b hc hb)
      (a.stackLeg c s.forget ha hc) (gerbeInclusion s h F c b hc hb)

theorem fibre_data : FibreData s h F a c b d ha hc hb hd := by
  obtain ⟨i,p,_,_,_,e⟩ := gerbe_image_square s h F a c b d ha hc hb hd
  exact ⟨point_algebraic_square s h F a c ha hc,point_range s h F c hc,
    model_residual_data s h F b c hb,toGerbe_equiv s h F c b hc hb,_,_,e⟩

end Projective
end NcCubic.Paper.RelativeFibre
