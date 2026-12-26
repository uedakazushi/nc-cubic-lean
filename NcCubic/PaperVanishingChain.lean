/- The algebraic chain rule for a constant alternating form applied
to polynomial vector fields. -/
module

public import NcCubic.PaperVanishingFields
public import NcCubic.PaperVanishingWeight

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
variable {r n p : ℕ} {Z : Variety r n}

theorem alt_coordinates (A : Alt r p) (v : Fin p → Vec r) :
    A v = ∑ I : Fin p → Idx r,
      (∏ i, v i (I i)) * A (fun i => Pi.single (I i) 1) := by
  let g (i : Fin p) (j : Idx r) : Vec r := v i j • Pi.single j 1
  have he : (fun i => ∑ j, g i j) = v := by
    ext i j
    simp [g,Finset.sum_apply,Pi.single_apply]
  have h := A.toMultilinearMap.map_sum (α := fun _ => Idx r) g
  rw [he] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro I _
  exact A.map_smul_univ (fun i => v i (I i)) (fun i => Pi.single (I i) 1)

def onFields (A : Alt r p) (V : Fin p → FieldVec r) : S r :=
  ∑ I : Fin p → Idx r, (∏ i, V i (I i)) * C (A (fun i => Pi.single (I i) 1))

theorem eval_onFields (x : Z.Point) (A : Alt r p) (V : Fin p → FieldVec r) :
    eval x.coord (onFields A V) = A (atPoint x ∘ V) := by
  rw [alt_coordinates]
  simp [onFields,atPoint]

theorem diff_onFields (x : Z.Point) (v : Vec r) (A : Alt r p) (V : Fin p → FieldVec r) :
    eval x.coord (D v (onFields A V)) =
      ∑ i, A (Function.update (atPoint x ∘ V) i (diff x v (V i))) := by
  simp only [onFields,map_sum,Derivation.leibniz,D_C,mul_zero,zero_add,smul_eq_mul,
    D_prod,Finset.mul_sum,map_mul,eval_C,map_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [alt_coordinates]
  apply Finset.sum_congr rfl
  intro I _
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp [diff]
  · simp [h,atPoint]

end NcCubic.Paper.LowTwist.Variety
