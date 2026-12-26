/- From a compatible family on standard affine opens to a single
alternating, horizontal tensor on the punctured affine cone. -/
module

public import NcCubic.PaperVanishingClear
public import NcCubic.PaperVanishingLaws
public import NcCubic.PaperVanishingPowers

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
variable {r n p : ℕ} {Z : Variety r n} (t : ℤ)
    (w : ∀ a, Z.chartForms a p)

def Coherent : Prop :=
  ∀ (u : Z.Args p) (a b : Idx r) (ha : u.x.coord a ≠ 0) (hb : u.x.coord b ≠ 0),
  u.x.coord a ^ t * (probe u a ha).value (w a) =
    u.x.coord b ^ t * (probe u b hb).value (w b)

def readout (u : Z.Args p) : ℂ :=
  let a := Classical.choose (Function.ne_iff.mp u.x.ne)
  let ha : u.x.coord a ≠ 0 := Classical.choose_spec (Function.ne_iff.mp u.x.ne)
  u.x.coord a ^ t * (probe u a ha).value (w a)

variable (hw : Coherent t w)
include hw

theorem readout_at (u : Z.Args p) (a : Idx r) (ha : u.x.coord a ≠ 0) :
    readout t w u = u.x.coord a ^ t * (probe u a ha).value (w a) :=
  hw u _ _ (Classical.choose_spec (Function.ne_iff.mp u.x.ne)) ha

theorem readout_regular : Z.Regular (readout t w) := by
  intro x
  obtain ⟨a,ha⟩ := Function.ne_iff.mp x.ne
  obtain ⟨m,g,hg⟩ := Z.clear_form a (w a)
  refine ⟨X a ^ (m+(-t).toNat+1),by rw [map_pow,eval_X]; exact pow_ne_zero _ ha,?_⟩
  have he : (X a:S r)^(m+(-t).toNat+1) • readout t w =
      (X a:S r)^(t.toNat+1) • g.val := by
    ext u
    rw [smul_value,smul_value,map_pow,map_pow,eval_X,pow_succ,pow_succ,
      mul_right_comm,mul_right_comm _ _ (g.val u)]
    by_cases hz : u.x.coord a = 0
    · rw [hz,mul_zero,mul_zero]
    rw [readout_at t w hw u a hz,clear_weight t m hz (hg u hz)]
  rw [he]
  exact Submodule.smul_mem _ _ g.property

theorem readout_horizontal : Horizontal (readout t w) := by
  intro u i hi
  obtain ⟨a,ha⟩ := Function.ne_iff.mp u.x.ne
  rw [readout_at t w hw u a ha,probe_horizontal _ _ _ _ _ hi,mul_zero]

theorem readout_skew : Skew (readout t w) := by
  intro u σ
  obtain ⟨a,ha⟩ := Function.ne_iff.mp u.x.ne
  rw [readout_at t w hw (u.perm σ) a ha,readout_at t w hw u a ha,
    probe_skew u a ha (w a) σ]
  exact mul_smul_comm _ _ _

theorem readout_nonpositive (ht : t ≤ p) : Nonpositive (readout t w) := by
  refine ⟨((p:ℤ)-t).toNat,?_⟩
  intro u z hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp u.x.ne
  have h : (u.scale z hz).x.coord a ≠ 0 := mul_ne_zero hz ha
  rw [readout_at t w hw _ a h,readout_at t w hw u a ha]
  exact scale_weight ht hz (probe_scale u a ha (w a) z hz h)

end NcCubic.Paper.LowTwist.Variety
