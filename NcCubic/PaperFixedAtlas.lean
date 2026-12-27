/- In the fixed case the standard atlas is finite étale.
Use 0426 for locality of finiteness on the target. -/
module
public import NcCubic.StackQuotientFiniteEtale
public import NcCubic.PaperFixedQuotient
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteFpqcLocalAtTarget

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open AlgebraicGeometry StackQuotient Family SchemeOrbit
variable {N : ℕ} (F : Equation N ℂ) (hN : 0 < N)
    {C : BigFppfSite.{0}} {H : Suitable C (presentation F hN)}
    (x : AlgebraicModel H)

theorem finiteEtaleAtlas : Charts.FiniteEtaleAtlas x :=
  Charts.atlas_of_finite_etale x (finite_source F hN) (etale_source F hN)
    (Space.isFinite_isLocalAtTarget_fppf.{0,0} C Base H.base)

end NcCubic.Paper.ProjectiveAut
