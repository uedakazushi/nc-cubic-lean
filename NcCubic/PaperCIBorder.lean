/- Alternating Jacobian minor with two free rows. -/
module

public import NcCubic.PaperCIDerivations
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open Matrix
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

abbrev L (I : Type) := I ⊕ Fin 2

variable (A : I → L I → R) (u v w : L I → R)

def border : R := (Matrix.of (Sum.elim A ![u,v])).det

theorem border_skew : border A v u = -border A u v := by
  have h : Sum.elim A ![v,u] = Sum.elim A ![u,v] ∘
      Equiv.swap (.inr 0) (.inr 1) := by
    funext i
    rcases i with i|i
    · simp [Equiv.swap_apply_def]
    · fin_cases i <;> simp
  unfold border
  rw [h]
  exact (detRowAlternating (R := R) (n := L I)).map_swap (Sum.elim A ![u,v]) (show (Sum.inr 0 : L I) ≠ .inr 1 by simp)

theorem border_self : border A u u = 0 :=
  detRowAlternating.map_eq_zero_of_eq (Sum.elim A ![u,u])
    (i := .inr 0) (j := .inr 1) rfl (by simp)

theorem border_repeat (i : I) : border A (A i) v = 0 :=
  detRowAlternating.map_eq_zero_of_eq (Sum.elim A ![A i,v])
    (i := .inl i) (j := .inr 0) rfl (by simp)

omit [Fintype I] [CommRing R] in
theorem border_update : Function.update (Sum.elim A ![v,v]) (.inr 0) u =
    Sum.elim A ![u,v] := by
  funext i
  rcases i with i|i
  · simp
  · fin_cases i <;> simp

theorem border_add : border A (u + w) v = border A u v + border A w v := by
  change detRowAlternating (Sum.elim A ![u+w,v]) =
    detRowAlternating (Sum.elim A ![u,v]) + detRowAlternating (Sum.elim A ![w,v])
  rw [← border_update,detRowAlternating.map_update_add,border_update,border_update]

theorem border_smul (t : R) : border A (t • u) v = t * border A u v := by
  change detRowAlternating (Sum.elim A ![t • u,v]) = t * detRowAlternating (Sum.elim A ![u,v])
  rw [← border_update,detRowAlternating.map_update_smul,border_update]
  rfl

theorem border_zero : border A 0 v = 0 := by
  simpa using border_smul A v v (0:R)

theorem border_single :
    border A (Pi.single (.inr 0) 1) (Pi.single (.inr 1) 1) =
      (Matrix.of fun i j => A i (.inl j)).det := by
  let M := Matrix.of (Sum.elim A ![Pi.single (.inr 0) 1,Pi.single (.inr 1) 1])
  have h : M.toBlocks₂₁ = 0 := by
    ext i j
    fin_cases i <;> simp [M,toBlocks₂₁]
  have h' : M.toBlocks₂₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,toBlocks₂₂,Pi.single_apply,one_apply]
  change M.det = M.toBlocks₁₁.det
  conv_lhs => rw [← fromBlocks_toBlocks M,h,h',det_fromBlocks_zero₂₁,det_one,mul_one]

end NcCubic.Paper.CIJacobian
