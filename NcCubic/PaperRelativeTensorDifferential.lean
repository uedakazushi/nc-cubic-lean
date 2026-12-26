/- Linear terms of the Plücker coordinates of a sum of block volumes.
At the standard frame, all other summands vanish to second order. -/
module
public import NcCubic.PaperRelativeChart
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial
variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m)

def selected (i : Slots e) : Fermat.Triple N :=
  match i.2 with
  | none => pivot e i.1
  | some (a,j) => Function.update (pivot e i.1) a j.val

def term (i : Slots e) (s : Fin k) : ChartRing e :=
  Fermat.plucker (active e (chart e) s) (selected e i)

def leading (i : Slots e) : ChartRing e :=
  match i.2 with
  | none => 1 + X (.inl i)
  | some (a,_) => if a = 0 then X (.inl i)
      else (1 + X (.inl ⟨i.1,none⟩)) * X (.inl i)

theorem term_self (i : Slots e) : term e i i.1 = leading e i := by
  rcases i with ⟨s,_|⟨a,j⟩⟩
  · simp [term,leading,selected,Fermat.plucker,chart,Matrix.det_fin_three,
      active_normalize,entry_pivot]
  · fin_cases a <;> simp [term,leading,selected,Fermat.plucker,chart,
      Matrix.det_fin_three,active_normalize,entry_pivot,entry_outside,Function.update]

theorem off_pivot (s t : Fin k) (h : t ≠ s) (a b : Fin 3) :
    eval 0 (active e (chart e) t a (pivot e s b)) = 0 := by
  change value (chart e) 0 (pivot e s b) (pivot e t a) = _
  rw [value_zero,Matrix.one_apply]
  simp [pivot,h.symm]

theorem others (i : Slots e) (s : Fin k) (hs : s ≠ i.1) :
    ∃ b : Fin 3, ∀ j, j ≠ b → ∀ a,
      eval 0 (active e (chart e) s a (selected e i j)) = 0 := by
  rcases i with ⟨t,_|⟨b,l⟩⟩
  · exact ⟨0,fun _ _ a => off_pivot e t s hs a _⟩
  · refine ⟨b,fun j hj a => ?_⟩
    simpa [selected,Function.update_of_ne hj] using off_pivot e t s hs a j

theorem det_others {σ : Type} [DecidableEq σ] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ ℂ))
    (h : ∃ b : Fin 3, ∀ j, j ≠ b → ∀ a, eval 0 (M a j) = 0) (i : σ) :
    eval 0 M.det = 0 ∧ eval 0 (pderiv i M.det) = 0 := by
  obtain ⟨b,hb⟩ := h
  fin_cases b
  · have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide)
    simp only [Matrix.det_fin_three,map_add,map_sub,pderiv_mul,map_mul,h1,h2,
      mul_zero,zero_mul,add_zero,sub_zero,and_self]
  · have h1 := hb 0 (by decide)
    have h2 := hb 2 (by decide)
    simp only [Matrix.det_fin_three,map_add,map_sub,pderiv_mul,map_mul,h1,h2,
      mul_zero,zero_mul,add_zero,sub_zero,and_self]
  · have h1 := hb 0 (by decide)
    have h2 := hb 1 (by decide)
    simp only [Matrix.det_fin_three,map_add,map_sub,pderiv_mul,map_mul,h1,h2,
      mul_zero,zero_mul,add_zero,sub_zero,and_self]

theorem off_term (i : Slots e) (s : Fin k) (h : s ≠ i.1) (j : ChartVar e) :
    eval 0 (term e i s) = 0 ∧ eval 0 (pderiv j (term e i s)) = 0 :=
  det_others _ (others e i s h) j

theorem derivative_X {σ : Type} [DecidableEq σ] (i j : σ) :
    eval 0 (pderiv j (X i : MvPolynomial σ ℂ)) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j; simp
  · simp [pderiv_X,h,Ne.symm h]

theorem derivative_self (i : Slots e) (j : ChartVar e) :
    eval 0 (pderiv j (term e i i.1)) = if j = .inl i then 1 else 0 := by
  rw [term_self]
  rcases i with ⟨s,_|⟨a,l⟩⟩
  · simp only [leading,map_add,Derivation.map_one_eq_zero,zero_add,derivative_X]
  · by_cases h : a = 0
    · simp only [leading,h,ite_true,derivative_X]
    · simp only [leading,h,ite_false,pderiv_mul,map_add,map_mul,eval_X,Pi.zero_apply,
        map_one,add_zero,mul_zero,zero_add,one_mul,derivative_X]

end NcCubic.Paper.Relative
