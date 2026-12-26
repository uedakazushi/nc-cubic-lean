/- A transition and its transpose describe a line and its dual.
Each embeds into a free module. The factors r are chosen so that
the formulas below require no division even when s_i vanishes. -/
module
public import NcCubic.PolarDepthExpand
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N k : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι}
set_option maxHeartbeats 500000

namespace Atlas
variable (D : Atlas F ι)

theorem exists_index : ∃ i, red F.form (D.t i) ≠ 0 := by
  let : IsDomain (R F.form) := D.integral
  by_contra! h
  have hd : 1 ≤ Module.depth (R F.form) (point F.form) (R F.form) :=
    (show (1 : ℕ∞) ≤ 4 by decide).trans D.depth_base
  exact one_ne_zero (Koszul.cancel D.base hd (w := 1) (fun i => by
    change red F.form (D.t i) * 1 = 0
    rw [h,mul_one]))

def index : ι := D.exists_index.choose

def axis (b : Bool) (a : ι) : R F.form :=
  if b then red F.form (D.A D.index a) else red F.form (D.A a D.index)

theorem axis_ne (b : Bool) : D.axis b ≠ 0 := by
  intro he
  exact D.exists_index.choose_spec (by
    change red F.form (D.A D.index D.index) = 0
    simpa [axis] using congrFun he D.index)

end Atlas

namespace Stage
variable (L : Stage D k) (b : Bool)

def T (i j : ι) := if b then L.g j i else L.g i j
def U (i a : ι) := if b then L.s i * D.A i a else L.u i * D.A a i
def r (i : ι) := if b then L.u i else L.s i
def coord (i a : ι) := red F.form (L.U b i a)

theorem rel_frame (i j : ι) :
    red F.form (L.T b i j) = red F.form (L.r b i) * L.coord b j i := by
  cases b <;> simp only [T,U,r,coord,Bool.false_eq_true,ite_false,ite_true,L.initial,map_mul] <;> ring

theorem rel_diag (i : ι) :
    red F.form (L.r b i) * L.coord b i i = red F.form (L.s i ^ 2) := by
  rw [← L.rel_frame]
  simp [T,L.mod_diagonal]

theorem coord_line (i : ι) : Parallel (D.axis b) (L.coord b i) := by
  intro a c
  cases b
  · simp only [coord,U,Atlas.axis,Bool.false_eq_true,ite_false,map_mul]
    linear_combination red F.form (L.u i) * D.rank a D.index c i
  · simp only [coord,U,Atlas.axis,ite_true,map_mul]
    linear_combination red F.form (L.s i) * D.rank D.index a i c

theorem coord_parallel (i j : ι) : Parallel (L.coord b i) (L.coord b j) := by
  have : IsDomain (R F.form) := D.integral
  exact Parallel.trans (D.axis_ne b) (L.coord_line b i).symm (L.coord_line b j)

theorem transport (i j a : ι) :
    L.coord b i a * red F.form (L.T b i j) =
      red F.form (L.s i ^ 2) * L.coord b j a := by
  rw [L.rel_frame,← L.rel_diag b i]
  linear_combination red F.form (L.r b i) * L.coord_parallel b i j a i

theorem T_degree (i j : ι) : (L.T b i j).IsHomogeneous (2*L.E) := by
  cases b
  · exact L.hg i j
  · exact L.hg j i

theorem T_trans {l : ℕ} (hl : l ≤ k) (i j a : ι) :
    red (F.form^l) (L.T b i j * L.T b j a) =
      red (F.form^l) (L.s j ^ 2 * L.T b i a) := by
  apply restrict hl
  cases b
  · exact L.transition i j a
  · rw [mul_comm]; exact L.transition a j i

theorem T_inflate (i j : ι) :
    L.inflate.T b i j = L.s i ^ 2 * L.s j ^ 2 * L.T b i j := by
  cases b
  · rfl
  · rw [mul_comm (L.s i ^ 2)]; rfl

theorem U_inflate (i a : ι) :
    L.inflate.U b i a = L.s i ^ 2 * L.U b i a := by
  cases b
  · exact mul_assoc _ _ _
  · change L.s i ^ 3 * D.A i a = L.s i ^ 2 * (L.s i * D.A i a)
    rw [pow_succ,mul_assoc]

end Stage
end NcCubic.Paper.Polar.Formal
