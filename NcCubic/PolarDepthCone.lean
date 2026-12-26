/- The cone is a global hypersurface of dimension N−1. Its closed
point at the vertex has the same local dimension, by Stacks 00P0.
In particular the local ring has dimension at least four for N ≥ 5. -/
module
public import NcCubic.PolarBaseLocus
public import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField
public import StacksFrontier.RingTheory.CompleteIntersection.Local

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open MvPolynomial Family LinearAction
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (F : Equation N ℂ) (hN : 5 ≤ N)
include hN

theorem cone_dimension : ringKrullDim (Cone F) = (↑(N-1) : WithBot ℕ∞) := by
  have hp := cubic_prime F (by omega)
  exact Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton ℂ (Fin N)
    (by rw [Nat.card_fin]; omega) F.form hp.ne_zero hp.not_isUnit

theorem cone_intersection : IsLocalCompleteIntersection ℂ (Cone F) := by
  apply IsGlobalCompleteIntersection.isLocalCompleteIntersection
  have hi : F.coneIdeal.toIdeal = Ideal.span (Set.range (fun _ : Fin 1 => F.form)) := by
    rw [Set.range_const]
    rfl
  exact Or.inr ⟨N,1,fun _ => F.form,Ideal.quotientEquivAlgOfEq ℂ hi,
    by omega,cone_dimension F hN⟩

theorem local_dimension : ringKrullDim (Local F) = (↑(N-1) : WithBot ℕ∞) := by
  let : IsDomain (Cone F) := domain F (by omega)
  obtain ⟨h,h'⟩ :=
    ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg
      ℂ (Cone F) (FractionRing (Cone F))
  exact (h' (vertex F) (Local F)).trans (h.symm.trans (cone_dimension F hN))

theorem local_dimension_ge : 4 ≤ ringKrullDim (Local F) := by
  rw [local_dimension F hN]
  exact_mod_cast (show 4 ≤ N-1 by omega)

/-- At the vertex the cone is Cohen--Macaulay, so that the depth
is the full local dimension. -/
theorem local_depth_eq :
    Module.depth (Local F) (m F) (Local F) = (↑(N-1) : ℕ∞) := by
  have h := (cone_intersection F hN).isMaximalCohenMacaulay_localization (vertex F)
  exact WithBot.coe_injective (h.trans (local_dimension F hN))

theorem local_depth : (2 : ℕ∞) ≤ Module.depth (Local F) (m F) (Local F) := by
  rw [local_depth_eq F hN]
  exact_mod_cast (show 2 ≤ N-1 by omega)

end NcCubic.Paper.Polar
