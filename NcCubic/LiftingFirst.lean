/- The first cohomology of the structure sheaf on the ambient space. -/
module
public import NcCubic.LiftingValues
public import NcCubic.LiftingBoundary
public import NcCubic.LiftingIdealSequence

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Geometry.ProjectiveCohomology Geometry.ProjectiveCoordinateDerivatives
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
attribute [local instance] alg connected_open
set_option maxHeartbeats 700000
variable {n : ℕ} (I : (P n).IdealSheafData)

theorem ambient_constants (n : ℕ) : Function.Bijective (scalar (base n)) := by
  have := proper n
  exact constant_functions (base n)

theorem dim_pos (hd : Positive I) [Nonempty I.subscheme] : 0 < n := by
  cases n with
  | succ => omega
  | zero =>
    obtain ⟨x⟩ := ‹Nonempty I.subscheme›
    apply False.elim
    apply (hd x).not_subsingleton
    apply collapse (base 0) I.subschemeι coordinateOpen (fun k => (aff k).2) union_charts
    intro k V
    apply coordinates_constant (base 0) I.subschemeι _ (coordinates k) (fun _ => rfl)
    exact fun j => Fin.elim0 j

theorem first_zero (hn : 0 < n) : IsZero (first (P n).unitModule) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let e : ProjectiveSpectrum.Proj.twistingSheaf (polyGrading ℂ (m+1)) 0 ≅
      (P (m+1)).unitModule :=
    Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading ℂ (m+1))
  have h := isZero_cohomologySheaf_twistingSheaf (A := ℂ) (m := m) (d := 0)
    (by omega) 1 (Or.inr zero_lt_one)
  exact h.of_iso (((glob (P (m+1))).rightDerived 1).mapIso e).symm

end NcCubic.Paper.Lifting
