/- A-v66, prop:pg-triple-lifting-obstruction. -/
module
public import NcCubic.LiftingExact
public import NcCubic.LiftingCentre

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry
attribute [local instance] secAlg
set_option maxHeartbeats 800000

variable {n d q : ℕ} {I : (P n).IdealSheafData} {F : A0 n d} (hn : F ≠ 0)
    (hi : Inside I F) [Smooth (projection (Xeq F))] [Smooth (projection I)]
    [Nonempty I.subscheme] (hd : Positive I) (hq : 1 ≤ q)

theorem poly_lift (s : onSections I F (q+1)) :
    delta hd hq hn hi s = 0 ↔ ∃! h : Homogeneous n d,
      Vanishes I (q+1) (polynomial h) ∧ restriction F (polynomial h) = s.val := by
  rw [exact_lift hn hi hd hq]
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨polynomial.symm h.val,?_,?_⟩
    · dsimp only
      rw [LinearEquiv.apply_symm_apply]
      exact ⟨h.property,rfl⟩
    · intro g hg
      apply polynomial.injective
      rw [LinearEquiv.apply_symm_apply]
      exact restricts_injective hn hi hq hg.1 h.property hg.2
  · rintro ⟨h,⟨hv,he⟩,_⟩
    exact ⟨⟨polynomial h,hv⟩,Subtype.ext he⟩

/-- Take r=q+1. The equation lives in the actual degree-d section module,
canonically identified with homogeneous forms. The two arrows are fixed,
including the normalization of the obstruction class. -/
def Conclusion : Prop :=
  (∀ t : Sec (I^q), obstructionIso I hd q hq (-(connecting (I^q) t)) =
    classOf I (valuesEquiv I q hq hd t)) ∧
  (∀ s : B0 F, Along I F (q+1) s ↔ OnPower hi (q+1) s) ∧
  Function.Injective (restrict hn hi q) ∧
  Function.Exact (restrict hn hi q) (delta hd hq hn hi) ∧
  (∀ s : onSections I F (q+1), delta hd hq hn hi s = 0 ↔
    ∃! h : Homogeneous n d,
      Vanishes I (q+1) (polynomial h) ∧ restriction F (polynomial h) = s.val) ∧
  (ConnectedSpace I.subscheme → Function.Bijective (restrict hn hi q)) ∧
  (∀ s : onSections I F (q+1),
    (∃ h : A0 n d, ∃ t, restriction F h = s.val ∧ Solution I F q h t) ∧
    ∀ (h : A0 n d) t, restriction F h = s.val → Solution I F q h t →
      delta hd hq hn hi s = classOf I (valuesEquiv I q hq hd t))

theorem conclusion : Conclusion hn hi hd hq :=
  ⟨sign I hd q hq,along_iff_onPower hi _,restrict_injective hn hi hq,
    exact_sections hn hi hd hq,poly_lift hn hi hd hq,fun _ => connected_lift hn hi hd hq,
    fun s => ⟨solution_of_section hd hn hi s,fun _ _ he hs =>
      liftClass_eq hd hq hn hi s he hs⟩⟩

end NcCubic.Paper.Lifting

namespace NcCubic.Paper
open AlgebraicGeometry Lifting

def LiftingStatement : Prop :=
  ∀ {n d : ℕ} (F : A0 n d) (hn : F ≠ 0) [Smooth (projection (Xeq F))]
    (I : (P n).IdealSheafData) [Smooth (projection I)] [Nonempty I.subscheme]
    (hi : Inside I F) (hd : Positive I), ∀ (q : ℕ) (hq : 1 ≤ q), Conclusion hn hi hd hq

theorem lifting : LiftingStatement := by
  intro n d F hn _ I _ _ hi hd q hq
  exact conclusion hn hi hd hq

end NcCubic.Paper
