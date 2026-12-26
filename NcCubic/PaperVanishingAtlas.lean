/- Descent on the standard affine atlas and vanishing of the family. -/
module

public import NcCubic.PaperVanishingDetect
public import NcCubic.PaperVanishingReadout
public import NcCubic.PaperVanishingEuler

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
variable {r n p : ℕ} {Z : Variety r n} (t : ℤ)
    (w : ∀ a, Z.chartForms a p)

theorem atlas_vanishing (hp : 0 < p) (hn : p < n) (ht : t ≤ p)
    (hw : Coherent t w) (a : Idx r) : w a = 0 := by
  have he := cone_vanishing hp hn (readout t w)
    (readout_regular t w hw) (readout_nonpositive t w hw ht)
    (readout_skew t w hw) (readout_horizontal t w hw)
  apply chart_detect a
  intro u ha
  have h := (readout_at t w hw u a ha).symm.trans (congrFun he u)
  exact (mul_eq_zero.mp h).resolve_left (zpow_ne_zero _ ha)

end NcCubic.Paper.LowTwist.Variety
