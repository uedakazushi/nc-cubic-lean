/- The essential image of the stabilizer quotient is algebraic,
reduced, locally Noetherian, with a unique point over the given
cubic. The smooth atlas is the spectrum of the ground field. -/
module
public import NcCubic.PolarRelativeResidualData
public import NcCubic.StackQuotientRelativeAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalence
public import NcCubic.PolarRelativeModelGerbe
public import NcCubic.PolarRelativeAtlasSurj

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family
open Descent (Model atlas ResidualData)
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)
    (b : Model (quotientStack (h.residual F).realization))
    (c : Model (quotientStack h.cubic.realization))

theorem residual_atlas_smooth
    (hb : IsAlgebraicStack.{0,0} C Base h.cubic.base b.small) :
    IsRelativelySmooth C Base h.cubic.base (atlas (h.residual F).realization b) := by
  have := (gerbe_source_etale F).1
  exact StackQuotient.Charts.atlas_smooth (h.residual F) (X := b.cfg)
    b.equiv.symm hb (inferInstanceAs (Smooth (gerbe F).source.left))

theorem model_residual_algebraic
    (hb : IsAlgebraicStack.{0,0} C Base h.cubic.base b.small) :
    IsAlgebraicStack.{0,0} C Base h.cubic.base (Descent.imageCFG
      (b.mor c (h.residualMap F))).val :=
  (isAlgebraicStack_iff_of_equivalence C Base h.cubic.base
    (Descent.imageEquiv (b.mor c (h.residualMap F)) (h.model_residual_full F b c).1
      (h.model_residual_full F b c).2)).mp hb

theorem model_residual_data
    (hb : IsAlgebraicStack.{0,0} C Base h.cubic.base b.small) :
    ResidualData (b.mor c (h.residualMap F)) (h.modelPoint F c) :=
  Descent.residual_data (b.mor c (h.residualMap F)) (h.modelPoint F c)
    (h.model_residual_full F b c).1 (h.model_residual_full F b c).2
    (h.model_residual_subsingleton F b) (h.model_residual_range F b c)
    (h.residual F).objectSite (atlas (h.residual F).realization b)
    (h.residual_atlas_smooth F b hb)
    (Descent.atlas_surjective (h.residual F).realization b)
    (h.residual_atlas F).1 (h.residual_atlas F).2

end Sites
end NcCubic.Paper.RelativeFibre
