/- Independent directions x_{s,i} u_j² and u_j³ in the fixed-restriction
space and their images under the equation maps. -/
module

public import NcCubic.PaperZeroCIParameters

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial CriticalCover
open BlockRank (Potentials Poly)
open PlaneGradient (restrict total)

variable {k m : ℕ} (s : Fin k) (i : Fin 3) (j : Fin m)

def blockDirection : variations k m :=
  ⟨fun t => if t = s then X (.inl i) * X (.inr j)^2 else 0, by
    intro t
    by_cases ht : t = s
    · simp only [ite_eq_left ht]
      refine ⟨(isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).pow 2),?_⟩
      simp [restrict]
    · simp only [ite_eq_right ht]
      exact ⟨isHomogeneous_zero _ _ _,by simp [restrict]⟩⟩

def centralDirection : variations k m :=
  ⟨fun t => if t = s then X (.inr j)^3 else 0, by
    intro t
    by_cases ht : t = s
    · simp only [ite_eq_left ht]
      exact ⟨(isHomogeneous_X _ _).pow 3,by simp [restrict]⟩
    · simp only [ite_eq_right ht]
      exact ⟨isHomogeneous_zero _ _ _,by simp [restrict]⟩⟩

theorem block_change (a : Fin 3) :
    blockMap s a (blockDirection s i j) = if a = i then X (.inr j)^2 else 0 := by
  change pderiv (.inl a) ((blockDirection s i j).val s) = _
  simp [blockDirection,pderiv_X,Pi.single_apply,eq_comm]

theorem total_change :
    totalMap k m (blockDirection s i j) = X (.inl (s,i)) * X (.inr j)^2 := by
  change total (blockDirection s i j).val = _
  rw [total,Finset.sum_eq_single s]
  · simp [blockDirection,blockVariable]
  · intro t _ ht
    simp [blockDirection,ht]
  · simp

theorem grad_change (a : Fin k × Fin 3) :
    gradMap a (blockDirection s i j) = if a = (s,i) then X (.inr j)^2 else 0 := by
  change pderiv (.inl a) (totalMap k m (blockDirection s i j)) = _
  rw [total_change]
  simp [pderiv_X,Pi.single_apply,eq_comm]

theorem total_central : totalMap k m (centralDirection s j) = X (.inr j)^3 := by
  change total (centralDirection s j).val = _
  rw [total,Finset.sum_eq_single s]
  · simp [centralDirection,blockVariable]
  · intro t _ ht
    simp [centralDirection,ht]
  · simp

theorem grad_central (a : Fin k × Fin 3) : gradMap (m := m) a (centralDirection s j) = 0 := by
  change pderiv (.inl a) (totalMap k m (centralDirection s j)) = _
  rw [total_central]
  simp [pderiv_X]

end NcCubic.Paper.ResidualZero
