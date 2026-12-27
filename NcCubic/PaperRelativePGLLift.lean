/- Rank-one identities and the normalized GL lift of a projective
linear transformation over a mixed-coordinate principal open. -/
module
public import NcCubic.PaperRelativePGLPoints
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family MvPolynomial
open RelativeGroup (Entry)
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
variable {x : Tuple N A} (h : IsPoint x)

private theorem eval_mixed (y : Tuple N A) (i j : Entry N) :
    aeval y (mixed (X : Tuple N (Poly N)) i j) = mixed y i j := aeval_X _ _

include h

theorem IsPoint.rankOne (i j a b : Entry N) :
    mixed x a j * mixed x i b = mixed x i j * mixed x a b := by
  have e := h.identity (mixed X a j * mixed X i b) (mixed X i j * mixed X a b)
  simp only [map_mul,eval_mixed] at e
  apply e
  intro B _ _ g
  simp only [mixed_raw]
  ring

theorem IsPoint.trace (a c : Fin N) :
    ∑ b, mixed x (a,b) (c,b) = if a = c then 1 else 0 := by
  have e := h.identity (∑ b, mixed X (a,b) (c,b)) (if a = c then 1 else 0)
  simp only [map_sum,eval_mixed,apply_ite (aeval _),map_one,map_zero] at e
  apply e
  intro B _ _ g
  have he := congrArg (fun M : Matrix (Fin N) (Fin N) B => M a c) g.1.val_inv
  simp only [Matrix.mul_apply,Matrix.one_apply] at he
  exact he

theorem IsPoint.trace' (a c : Fin N) :
    ∑ b, mixed x (b,c) (b,a) = if a = c then 1 else 0 := by
  have e := h.identity (∑ b, mixed X (b,c) (b,a)) (if a = c then 1 else 0)
  simp only [map_sum,eval_mixed,apply_ite (aeval _),map_one,map_zero] at e
  apply e
  intro B _ _ g
  have he := congrArg (fun M : Matrix (Fin N) (Fin N) B => M a c) g.1.inv_val
  simp only [Matrix.mul_apply,Matrix.one_apply] at he
  simp only [mixed_raw,mul_comm]
  exact he

theorem IsPoint.unit_chart [IsLocalRing A] (hN : 0 < N) :
    ∃ i j, IsUnit (mixed x i j) := by
  let a : Fin N := ⟨0,hN⟩
  obtain ⟨b,_,hb⟩ := IsLocalRing.exists_of_isUnit_sum
    (show IsUnit (∑ b, mixed x (a,b) (a,b)) by simp [h.trace a a])
  exact ⟨_,_,hb⟩

theorem IsPoint.liftMatrix {i j : Entry N} (u : Aˣ) (hu : mixed x i j = ↑u) :
    ∃ g : GLN N A, (∀ a b, g.val a b = mixed x (a,b) j * ↑u⁻¹) ∧
      ∀ a b, (g⁻¹).val a b = mixed x i (b,a) := by
  have hm (a b : Entry N) : mixed x a j * ↑u⁻¹ * mixed x i b = mixed x a b := by
    rw [mul_right_comm,h.rankOne i j,hu,mul_right_comm,Units.mul_inv,one_mul]
  let g : Matrix (Fin N) (Fin N) A := fun a b => mixed x (a,b) j * ↑u⁻¹
  let k : Matrix (Fin N) (Fin N) A := fun a b => mixed x i (b,a)
  have hg : g * k = 1 := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply,← h.trace]
    exact Finset.sum_congr rfl fun b _ => hm (a,b) (c,b)
  have hk : k * g = 1 := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply,← h.trace']
    exact Finset.sum_congr rfl fun b _ => (mul_comm _ _).trans (hm (b,c) (b,a))
  exact ⟨⟨g,k,hg,hk⟩,fun _ _ => rfl,fun _ _ => rfl⟩

theorem IsPoint.lift {i j : Entry N} (d : IsUnit (mixed x i j)) :
    ∃ g : Change N A, raw g = x ∧ RelativeGroup.entry g true i = 1 ∧ g.2 = 1 := by
  obtain ⟨u,hu⟩ := d
  obtain ⟨g,hg,hk⟩ := h.liftMatrix u hu.symm
  refine ⟨(g,1),?_,(hg i.1 i.2).trans (by rw [← hu,Units.mul_inv]),rfl⟩
  funext ⟨a,b⟩
  change g.val a.1 a.2 * (g⁻¹).val b.2 b.1 = mixed x a b
  rw [hg,hk]
  change mixed x a j * ↑u⁻¹ * mixed x i b = mixed x a b
  rw [mul_right_comm,h.rankOne i j,← hu,mul_right_comm,Units.mul_inv,one_mul]

theorem IsPoint.lift_local [IsLocalRing A] (hN : 0 < N) : ∃ g : Change N A, raw g = x := by
  obtain ⟨_,_,d⟩ := h.unit_chart hN
  obtain ⟨g,hg,_⟩ := h.lift d
  exact ⟨g,hg⟩

end NcCubic.Paper.RelativePGL
