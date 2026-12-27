/- Fibre results on the original stackifications and the very same
morphism on arbitrary algebraic models. The latter include the strict
full subcategory realizing the residual gerbe. -/
module
public import NcCubic.StackQuotientAlgebraicModel
public import NcCubic.StackQuotientModelDM
public import NcCubic.PolarRelativePointedFibres
public import NcCubic.PolarRelativePGLStack
public import NcCubic.PolarRelativePointLift
public import NcCubic.PolarRelativeGerbePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Supports
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack
open StackQuotient RelativeFibre RelativeFibre.Descent SchemeOrbit Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
variable {n : ℕ} {C : BigFppfSite.{0}} {hN : 0 < n+1}
    (s : Supports C hN) (t : Sites C hN) (F : Equation (n+1) ℂ)

theorem residual_dm (h : (t.residual F).HasModel) : (t.residual F).FiniteTypeDM := by
  have he := (gerbe_source_etale F).1
  refine ⟨(t.residual F).dm_of_etale h he,h,(t.residual F).finite_models inferInstance ?_⟩
  change LocallyOfFiniteType (𝟙 Base) ∧ QuasiCompact (𝟙 Base)
  exact ⟨inferInstance,inferInstance⟩

def ComplexPoints : Prop :=
  ∀ (a : AlgebraicModel s.pair) (c : AlgebraicModel s.cubic),
    Projective.ComplexRepresentatives s t a.data c.data a.algebraic c.algebraic

theorem complexPoints : s.ComplexPoints t :=
  fun a c => Projective.complex_representatives s t a.data c.data a.algebraic c.algebraic

def FibreComparison : Prop :=
  Projective.Fibres s t F ∧
  ∀ (a : AlgebraicModel s.pair) (c : AlgebraicModel s.cubic)
    (b : AlgebraicModel (t.residual F)) (d : AlgebraicModel (t.fixed F)),
    Projective.PointedFibres s t F a.data c.data b.data d.data
      a.algebraic c.algebraic b.algebraic d.algebraic

theorem fibreComparison : s.FibreComparison t F :=
  ⟨Projective.fibres s t F,fun a c b d =>
    Projective.pointed_fibres s t F a.data c.data b.data d.data
      a.algebraic c.algebraic b.algebraic d.algebraic⟩

end NcCubic.Paper.RelativePGL.Supports
