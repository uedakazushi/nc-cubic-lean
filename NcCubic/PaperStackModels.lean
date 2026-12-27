/- On each of the presentations the remaining inputs to finite type
and the Deligne–Mumford condition are the algebraic model and, for
the positive-dimensional groups, a covering slice. -/
module
public import NcCubic.PaperFixedStatement
public import NcCubic.StackQuotientModelDM
public import NcCubic.PaperAutStackProjectiveChart

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem fixed_of_models (ha : ∀ (n : ℕ), 3 ≤ n →
    ∀ (F : Family.Equation (n+2) ℂ) (C : BigFppfSite.{0})
      (H : Suitable C (ProjectiveAut.presentation F (Nat.succ_pos (n+1)))),
      H.HasModel) : FixedStatement := by
  apply fixed_of_dm
  intro n hn F C H
  have h := ha n hn F C H
  exact ⟨H.dm_of_etale h (ProjectiveAut.etale_source F _),h⟩

variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N}

namespace RelativePGL.Supports
variable (s : Supports C hN)

theorem pair_of_model (h : s.pair.HasModel) (u : Slice.Cover s.pair) :
    s.pair.FiniteTypeDM :=
  s.pair.finiteTypeDM_of_cover h (AutStack.Projective.finiteType_pair s) u

theorem cubic_of_model (h : s.cubic.HasModel) (u : Slice.Cover s.cubic) :
    s.cubic.FiniteTypeDM :=
  s.cubic.finiteTypeDM_of_cover h (AutStack.Projective.finiteType_cubic s) u

end RelativePGL.Supports
end NcCubic.Paper
