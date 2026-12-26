/- Reindex the component quotient as ℂ² modulo the diagonal. -/
module
public import NcCubic.SplitLiftComponents
public import NcCubic.LiftingQuotient

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open AlgebraicGeometry
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
open Lifting (Classes diagonal classOf Constants)
set_option maxHeartbeats 550000

def diag : Submodule ℂ (Fin 2 → ℂ) where
  carrier := {v | ∃ c : ℂ, v = fun _ => c}
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,rfl⟩
  smul_mem' := by
    rintro b _ ⟨a,rfl⟩
    exact ⟨b*a,rfl⟩
  zero_mem' := ⟨0,rfl⟩

abbrev PairClasses := (Fin 2 → ℂ) ⧸ diag

variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

def pair : Constants (I e hg) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := v ∘ (index e hg).symm
  invFun u := u ∘ (index e hg)
  left_inv v := funext fun i => congrArg v ((index e hg).symm_apply_apply i)
  right_inv u := funext fun i => congrArg u ((index e hg).apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_diag : (diagonal (I e hg)).map (pair e hg).toLinearMap = diag := by
  ext v
  constructor
  · rintro ⟨w,⟨c,rfl⟩,rfl⟩
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun _ => c,⟨c,rfl⟩,rfl⟩

def coordinates : Classes (I e hg) ≃ₗ[ℂ] PairClasses :=
  Submodule.Quotient.equiv _ _ (pair e hg) (pair_diag e hg)

theorem coordinates_mk (v : Constants (I e hg)) :
    coordinates e hg (classOf (I e hg) v) = diag.mkQ (pair e hg v) := rfl

theorem pair_pt (v : Constants (I e hg)) (s : Fin 2) (x : curve hg s) :
    pair e hg v s = v (.mk (pt e hg s x)) := by
  change v ((index e hg).symm s) = _
  exact congrArg v ((index e hg).symm_apply_eq.mpr (index_pt e hg s x).symm)

def nonDiagonal : PairClasses := diag.mkQ ![0,1]

theorem distinct : nonDiagonal ≠ 0 := by
  intro hz
  obtain ⟨c,hc⟩ : ∃ c : ℂ, (![0,1] : Fin 2 → ℂ) = fun _ => c :=
    (Submodule.Quotient.mk_eq_zero diag).mp hz
  exact zero_ne_one (α := ℂ) ((congrFun hc 0).trans (congrFun hc 1).symm)

end NcCubic.Paper.SplitLift
