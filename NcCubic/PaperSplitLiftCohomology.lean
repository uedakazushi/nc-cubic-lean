/- The cohomological calculation in A-v66, Remark
pg-split-elliptic-lift-obstruction. For the disjoint union of the
two plane cubics all positive powers of the ideal sheaf have
one-dimensional first cohomology. -/
module
public import NcCubic.PaperObstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open AlgebraicGeometry
open Split (Coord Forms)
open Lifting (idealH1 obstructionIso)
attribute [local instance] Lifting.secAlg smooth centre_smooth
set_option maxHeartbeats 700000

/-- Use the order in which the correction has values (0,1). -/
def difference : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 1 - v 0
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' a v := by simp [mul_sub]

theorem ker_difference : LinearMap.ker difference = diag := by
  ext v
  change v 1 - v 0 = 0 ↔ ∃ c : ℂ, v = fun _ => c
  rw [sub_eq_zero]
  constructor
  · intro h
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact h
  · rintro ⟨c, rfl⟩
    rfl

theorem surjective_difference : Function.Surjective difference := by
  intro c
  refine ⟨![0,c], ?_⟩
  exact sub_zero c

def differenceEquiv : PairClasses ≃ₗ[ℂ] ℂ :=
  (Submodule.quotEquivOfEq _ _ ker_difference.symm).trans
    (difference.quotKerEquivOfSurjective surjective_difference)

theorem difference_mk (v : Fin 2 → ℂ) : differenceEquiv (diag.mkQ v) = v 1 - v 0 := rfl

variable (e : Coord ≃ Ind) {g : Forms} (hg : ResidualZero.FixedSmooth g)

/-- H¹ of a positive power of the centre ideal, computed using the
actual first right derived functor of global sections. -/
def powerH1 (q : ℕ) (hq : 1 ≤ q) : idealH1 ((I e hg)^q) ≃ₗ[ℂ] ℂ :=
  (obstructionIso (I e hg) (positive e hg) q hq).trans
    ((coordinates e hg).trans differenceEquiv)

theorem powerH1_dimension (q : ℕ) (hq : 1 ≤ q) :
    Module.finrank ℂ (idealH1 ((I e hg)^q)) = 1 := by
  rw [(powerH1 e hg q hq).finrank_eq, Module.finrank_self]

/-- The case of the reduced disconnected centre. -/
def centreH1 : idealH1 (I e hg) ≃ₗ[ℂ] ℂ := by
  exact (congrArg (fun J : (Lifting.P 5).IdealSheafData => idealH1 J ≃ₗ[ℂ] ℂ)
    (pow_one (I e hg))).mp (powerH1 e hg 1 le_rfl)

theorem centre_disconnected : ¬ConnectedSpace (I e hg).subscheme := by
  intro h
  have he := index e hg
  exact zero_ne_one (α := Fin 2) (he.symm.injective (Subsingleton.elim _ _))

theorem centreH1_dimension : Module.finrank ℂ (idealH1 (I e hg)) = 1 := by
  rw [(centreH1 e hg).finrank_eq, Module.finrank_self]

/-- The obstruction as an element of the second-power cohomology. -/
def obstructionH1 : idealH1 ((I e hg)^2) :=
  (obstructionIso (I e hg) (positive e hg) 2 (by decide)).symm (obstructionClass e hg)

/-- Every local correction to the chosen lift gives this obstruction
under the negative of the connecting map. -/
theorem obstructionH1_of_solution {t : Lifting.Sec ((I e hg)^2)}
    (ht : Lifting.Solution (I e hg) (F e hg) 2 (G e hg) t) :
    obstructionH1 e hg = -Lifting.connecting ((I e hg)^2) t := by
  apply (obstructionIso (I e hg) (positive e hg) 2 (by decide)).injective
  rw [obstructionH1, LinearEquiv.apply_symm_apply, Lifting.sign]
  exact Lifting.liftClass_eq (positive e hg) (q := 2) (by decide) (ne e hg) (inside e hg)
    (sectionG e hg) rfl ht

theorem obstructionH1_solution :
    ∃ t : Lifting.Sec ((I e hg)^2), Lifting.Solution (I e hg) (F e hg) 2 (G e hg) t ∧
      obstructionH1 e hg = -Lifting.connecting ((I e hg)^2) t := by
  obtain ⟨t, ht⟩ := Lifting.Solution.exists_of_along (ne e hg) (inside e hg)
    (q := 2) (h := G e hg) (triple e hg)
  exact ⟨t, ht, obstructionH1_of_solution e hg ht⟩

theorem obstructionH1_value : powerH1 e hg 2 (by decide) (obstructionH1 e hg) = 1 := by
  rw [obstructionH1, powerH1, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, value, nonDiagonal, difference_mk]
  exact sub_zero (1 : ℂ)

theorem obstructionH1_nonzero : obstructionH1 e hg ≠ 0 := by
  intro h
  have hm := obstructionH1_value e hg
  rw [h, map_zero] at hm
  exact zero_ne_one hm

end NcCubic.Paper.SplitLift
