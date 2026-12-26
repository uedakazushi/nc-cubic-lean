/- The two explicit logarithmic formulas, with u₁ or f₁ as denominator.
The identities hold wherever the displayed factors do not vanish. -/
module
public import NcCubic.PaperLogIndices

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {k m : ℕ}

def WithCenter (f : Potentials k (m+1)) : Prop :=
  ∀ x : Space k (m+1), (∀ i, x (.inr i) ≠ 0) → (∀ s, eval x (part f s) ≠ 0) →
    ∀ v : Base k m → Space k (m+1),
    quotientForm (system f ∘ firstCenter k m) x (fun i => (ℂ ∙ x).mkQ (v i)) =
      ((∏ i, x (.inr i)) * ∏ s, eval x (part f s)) *
        (Matrix.of fun i j => Sum.elim
          (fun l : Fin m => dlog (X (.inr l.succ)) (X (.inr 0)) 1 x (v j))
          (fun s => dlog (part f s) (X (.inr 0)) 3 x (v j)) i).det

def WithoutCenter (f : Potentials (k+1) 0) : Prop :=
  ∀ x : Space (k+1) 0, (∀ s, eval x (part f s) ≠ 0) → ∀ v : Fin k → Space (k+1) 0,
    quotientForm (system f ∘ firstBlock k) x (fun i => (ℂ ∙ x).mkQ (v i)) =
      3 * (∏ s, eval x (part f s)) *
        (Matrix.of fun i j => dlog (part f i.succ) (part f 0) 1 x (v j)).det

theorem withCenter {f : Potentials k (m+1)} (hf : ∀ s, (f s).IsHomogeneous 3) :
    WithCenter f := by
  intro x hx hz v
  let e := firstCenter k m
  have hw : Weighted (system f ∘ e) 1 weight := by
    constructor
    · exact isHomogeneous_X ℂ _
    · intro i
      rw [one_mul]
      cases i with
      | inl i => exact isHomogeneous_X ℂ _
      | inr s => exact (hf s).rename_isHomogeneous
  have hne : ∀ i, eval x (system f i) ≠ 0 := by
    rintro (i|s)
    · exact (eval_X _).trans_ne (hx i)
    · exact hz s
  have hp : (∏ i, eval x ((system f ∘ e) i)) = (∏ i, x (.inr i)) * ∏ s, eval x (part f s) := by
    rw [show (∏ i, eval x ((system f ∘ e) i)) = ∏ i, eval x (system f i) from
      Equiv.prod_comp e (fun i => eval x (system f i))]
    simp [Fintype.prod_sum_type,system]
  rw [quotientForm_apply,hw.logarithmic x (fun i => hne (e i)),hp,Nat.cast_one,one_mul]
  congr 2
  ext i j
  cases i <;> rfl

theorem withoutCenter {f : Potentials (k+1) 0} (hf : ∀ s, (f s).IsHomogeneous 3) :
    WithoutCenter f := by
  intro x hz v
  let e := firstBlock k
  have hw : Weighted (system f ∘ e) 3 (fun _ => 1) :=
    ⟨(hf 0).rename_isHomogeneous, fun i => (hf i.succ).rename_isHomogeneous⟩
  have hne : ∀ i, eval x (system f i) ≠ 0 := by
    rintro (i|s)
    · exact Fin.elim0 i
    · exact hz s
  have hp : (∏ i, eval x ((system f ∘ e) i)) = ∏ s, eval x (part f s) := by
    rw [show (∏ i, eval x ((system f ∘ e) i)) = ∏ i, eval x (system f i) from
      Equiv.prod_comp e (fun i => eval x (system f i))]
    simp [Fintype.prod_sum_type,system]
  rw [quotientForm_apply,hw.logarithmic x (fun i => hne (e i)),hp]
  simp [e,system]

def Logarithmic {m : ℕ} : Potentials (k+1) m → Prop :=
  match m with
  | 0 => WithoutCenter
  | _+1 => WithCenter

theorem logarithmic {f : Potentials (k+1) m} (hf : ∀ s, (f s).IsHomogeneous 3) :
    Logarithmic f := by
  cases m with
  | zero => exact withoutCenter hf
  | succ m => exact withCenter hf

end NcCubic.Paper.Log
