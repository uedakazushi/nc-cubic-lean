/- Global functions on all infinitesimal neighbourhoods of the centre. -/
module
public import NcCubic.LiftingVanishing
public import NcCubic.LiftingExtension
public import NcCubic.LiftingSmooth

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Geometry Scheme.IdealSheafData
open ProjectiveCoordinateDerivatives
attribute [local instance] alg
set_option maxHeartbeats 600000
variable {n : ℕ}

abbrev projection (I : (P n).IdealSheafData) := I.subschemeι ≫ base n
theorem proper_closed (I : (P n).IdealSheafData) : IsProper (projection I) := by
  have := proper n
  exact inferInstanceAs (IsProper (I.subschemeι ≫ base n))

theorem connected_open (I : (P n).IdealSheafData) :
    LocallyConnectedSpace I.subscheme := by
  have := proper_closed I
  exact locally_connected (projection I)

attribute [local instance] connected_open

def LocallyScalar (I : (P n).IdealSheafData) : Prop :=
  ∀ s : Sec I, Piecewise (projection I) s

def Positive (I : (P n).IdealSheafData) : Prop :=
  ∀ x : I.subscheme, (connectedComponent x).Nontrivial

variable (I : (P n).IdealSheafData)

theorem powers_positive (hd : Positive I) (q : ℕ) (hq : 1 ≤ q) : Positive (I^q) := by
  have h : I^q ≤ I := fun U => (I.ideal U).pow_le_self (Nat.ne_of_gt hq)
  exact positive_image (inclusion h) (surj_incl h (I.support_pow q (Nat.ne_of_gt hq))) hd

theorem step_le (q : ℕ) : I^(q+1) ≤ I^q :=
  fun U => Ideal.pow_le_pow_right (I := I.ideal U) q.le_succ

theorem step_injective [Smooth (projection I)] (hd : Positive I) {q : ℕ} (hq : 1 ≤ q)
    (hc : LocallyScalar (I^q)) :
    Function.Injective (inclusion (step_le I q)).appTop := by
  intro s t he
  apply sub_eq_zero.mp
  have hz : (inclusion (step_le I q)).appTop (s-t) = 0 := by rw [map_sub,he,sub_self]
  apply charts_ext
  intro i
  obtain ⟨a,ha⟩ := lift_sec _ (s-t) (aff i)
  have ha' := ha.pull (step_le I q)
  rw [hz] at ha'
  have ha0 : Rep (I^q) 0 (0 : Γ(P n,(aff i).1)) := by unfold Rep; rw [map_zero,map_zero]
  have hm : a ∈ (I.ideal (aff i))^q := by
    simpa only [sub_zero,ideal_pow,Pi.pow_apply] using (Rep.diff (U := aff i) ha' ha0)
  have : Algebra.FormallySmooth ℂ (Γ(P n,coordinateOpen i) ⧸ I.ideal (aff i)) :=
    affine_smooth (base n) I (aff i)
  have hl := (coordinates i).infinitesimal_test hq hm
    (fun j => derivatives_zero I q (powers_positive I hd q hq) hc (s-t) i a ha i (i.succAbove j))
  have hmem : a ∈ (I^(q+1)).ideal (aff i) := hl
  rw [← ker_subschemeι_app] at hmem
  rw [map_zero]
  exact ha.symm.trans hmem

theorem functions [Smooth (projection I)] (hd : Positive I) (q : ℕ) (hq : 1 ≤ q) :
    LocallyScalar (I^q) := by
  induction q,hq using Nat.le_induction with
  | base =>
    rw [pow_one]
    have := proper_closed I
    exact smooth_constants (projection I)
  | succ q hq ih =>
    intro s
    let i := inclusion (step_le I q)
    have hs : Piecewise (i ≫ projection (I^(q+1))) (i.appTop s) := by
      have h : i ≫ projection (I^(q+1)) = projection (I^q) := by
        unfold projection
        rw [← Category.assoc,inclusion_subschemeι]
      rw [h]
      exact ih _
    have hi : Function.Surjective i := surj_incl _ (by
      rw [support_pow_succ,support_pow _ q (Nat.ne_of_gt hq)])
    obtain ⟨t,ht,he⟩ := extend _ _ hi hs
    exact (step_injective I hd hq ih he : t = s) ▸ ht

end NcCubic.Paper.Lifting
