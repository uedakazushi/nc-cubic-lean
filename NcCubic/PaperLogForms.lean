/- A-v66, prop:pg-log. Euler contraction and logarithmic differentials
as alternating maps of arbitrary degree, including degree zero. -/
module
public import NcCubic.PaperLogDifferential

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {I : Type} {k m : ℕ}

section
variable {V : Type}

def cons (x : V) (v : I → V) : Unit ⊕ I → V := Sum.elim (fun _ => x) v

@[simp] theorem cons_left (x : V) (v : I → V) (a : Unit) : cons x v (.inl a) = x := rfl
@[simp] theorem cons_right (x : V) (v : I → V) (i : I) : cons x v (.inr i) = v i := rfl

theorem cons_update [DecidableEq I] (x : V) (v : I → V) (i : I) (y : V) :
    cons x (Function.update v i y) = Function.update (cons x v) (.inr i) y := by
  funext j
  cases j <;> simp [Function.update_apply]

variable [AddCommGroup V] [Module ℂ V]

/-- Insertion into the first slot. -/
def insertFirst (A : V [⋀^(Unit ⊕ I)]→ₗ[ℂ] ℂ) (x : V) : V [⋀^I]→ₗ[ℂ] ℂ where
  toFun v := A (cons x v)
  map_update_add' := by
    intro _ v i y z
    simp only [cons_update, A.map_update_add]
  map_update_smul' := by
    intro _ v i c y
    simp only [cons_update, A.map_update_smul]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    exact A.map_eq_zero_of_eq (cons x v) (i := .inr i) (j := .inr j) h (by simpa)

theorem insertFirst_apply (A : V [⋀^(Unit ⊕ I)]→ₗ[ℂ] ℂ) (x : V) (v : I → V) :
    insertFirst A x v = A (cons x v) := rfl

theorem insertFirst_horizontal (A : V [⋀^(Unit ⊕ I)]→ₗ[ℂ] ℂ) (x : V)
    (v : I → V) (i : I) (h : v i = x) : insertFirst A x v = 0 :=
  A.map_eq_zero_of_eq (cons x v) (i := .inr i) (j := .inl ()) h (by simp)

end

variable [Fintype I] [DecidableEq I]

def dWedge (p : I → Poly k m) (x : Space k m) : Space k m [⋀^I]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => differential (p i) x)

theorem dWedge_apply (p : I → Poly k m) (x : Space k m) (v : I → Space k m) :
    dWedge p x v = (Matrix.of fun i j => differential (p i) x (v j)).det := by
  rw [← Matrix.det_transpose]
  rfl

/-- The global polynomial form before descending to the projective quotient. -/
def contracted (p : Unit ⊕ I → Poly k m) (x : Space k m) :
    Space k m [⋀^I]→ₗ[ℂ] ℂ := insertFirst (dWedge p x) x

theorem contracted_apply (p : Unit ⊕ I → Poly k m) (x : Space k m)
    (v : I → Space k m) :
    contracted p x v = (Matrix.of fun i j => differential (p i) x (cons x v j)).det := by
  rw [contracted, insertFirst_apply, dWedge_apply]

/-- A weighted homogeneous tuple with distinguished first entry.
The remaining degrees are multiples of the first. -/
structure Weighted (p : Unit ⊕ I → Poly k m) (w : ℕ) (d : I → ℕ) : Prop where
  first : (p (.inl ())).IsHomogeneous w
  rest : ∀ i, (p (.inr i)).IsHomogeneous (w * d i)

variable {p : Unit ⊕ I → Poly k m} {w : ℕ} {d : I → ℕ}

theorem Weighted.euler (h : Weighted p w d) (x : Space k m) (v : I → Space k m) :
    contracted p x v =
      (eulerMatrix (w : ℂ) (eval x (p (.inl ()))) (fun i => eval x (p (.inr i)))
        (fun i => (d i : ℂ)) (fun j => differential (p (.inl ())) x (v j))
        (Matrix.of fun i j => differential (p (.inr i)) x (v j))).det := by
  rw [contracted_apply]
  congr 1
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
    simp [eulerMatrix, differential_euler h.first, differential_euler (h.rest _)]

/-- On the complement of the divisors, Euler contraction equals the product
of the functions times the weight and the wedge of the logarithmic derivatives. -/
theorem Weighted.logarithmic (h : Weighted p w d) (x : Space k m)
    (hx : ∀ i, eval x (p i) ≠ 0) (v : I → Space k m) :
    contracted p x v =
      (w : ℂ) * (∏ i, eval x (p i)) *
        (Matrix.of fun i j => dlog (p (.inr i)) (p (.inl ())) (d i) x (v j)).det := by
  rw [h.euler, det_eulerMatrix _ _ _ _ _ _ (hx _) (fun i => hx (.inr i)),
    Fintype.prod_sum_type, show (∏ a : Unit, eval x (p (.inl a))) = eval x (p (.inl ())) by simp]
  simp only [dlog_apply _ _ _ _ _ (hx _) (hx _), logMatrix]
  rfl

end NcCubic.Paper.Log
