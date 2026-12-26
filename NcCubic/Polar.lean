/- Projective linearity of all scheme automorphisms of a smooth
complex cubic in at least five variables. -/
module
public import NcCubic.PolarDepthSplit
public import NcCubic.PolarFactorLinear

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open Family LinearAction CategoryTheory

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)

include hN in
/-- No Lefschetz or Picard-group hypothesis is needed. The splitting
is proved on the cone by finite-order deformations and a degree bound. -/
theorem linear : Linear F :=
  Formal.linear_of_split F hN (fun d A => Formal.split F hN d A)

/-- All complex automorphisms, as a group. -/
def automorphisms : Aut (over F) ≃* ProjectiveAut.group F :=
  LinearAction.equivalence F hN (linear F hN)

end NcCubic.Paper.Polar
