/- A surjection with constant local dimension difference gives the
same difference for total Krull dimensions, also on empty spaces. -/
module
public import StacksFrontier.Topology.Dimension.LocalKrullDim
public import Mathlib.Data.ENat.Lattice

@[expose] public section
namespace NcCubic.Paper.StackQuotient.Dim
open TopologicalSpace
set_option maxHeartbeats 300000
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem as_sup (V : Type*) [TopologicalSpace V] :
    topologicalKrullDim V = ⨆ v, topologicalKrullDimAt V v := by
  rw [topologicalKrullDim_eq_iSup_localKrullDim]
  simp_rw [topologicalKrullDimAt_eq_localKrullDim]

theorem plus (n : ℕ) (V : Type*) [TopologicalSpace V] :
    (⨆ v, topologicalKrullDimAt V v + (n : WithBot ℕ∞)) = topologicalKrullDim V + n := by
  rw [as_sup]
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    choose d hd using fun v : V => WithBot.ne_bot_iff_exists.mp (topologicalKrullDimAt_ne_bot v)
    simp_rw [← hd]
    rw [← WithBot.coe_iSup (by bddDefault)]
    change (⨆ v, (d v : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞)) =
      ((⨆ v, d v : ℕ∞) : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞)
    rw [← WithBot.coe_add, ENat.iSup_add, WithBot.coe_iSup (by bddDefault)]
    simp_rw [WithBot.coe_add]

theorem global_of_local (n : ℕ) (f : X → Y) (hs : Function.Surjective f)
    (hd : ∀ x : X, topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) + n) :
    topologicalKrullDim X = topologicalKrullDim Y + n := by
  rw [as_sup X,← plus]
  simp_rw [hd]
  exact hs.iSup_comp (fun y => topologicalKrullDimAt Y y + n)

end NcCubic.Paper.StackQuotient.Dim
