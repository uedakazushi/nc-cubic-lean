/- A fixed volume with both the pair slots and complementary slots
labelled. Its contraction with the actual exterior-algebra power of
the bivector has the expected factorial. -/
module
public import NcCubic.PaperLogComplement
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank ExteriorAlgebra
variable {k m : ℕ}

abbrev PairIndex (k : ℕ) := Fin k × Fin 2
abbrev Total (k m : ℕ) := PairIndex k ⊕ Base k m

/-- One volume convention, fixed for each k,m independently of the point. -/
def orientation (k m : ℕ) : Total k m ≃ BlockIndex k m where
  toFun := Sum.elim (fun p => .inl (p.1,p.2.castSucc))
    (Sum.elim Sum.inr (fun s => .inl (s,2)))
  invFun := Sum.elim (fun p => ![Sum.inl (p.1,0), Sum.inl (p.1,1), Sum.inr (.inr p.1)] p.2)
    (fun i => .inr (.inl i))
  left_inv := by
    rintro (⟨s,i⟩|i|s)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro (⟨s,i⟩|i)
    · fin_cases i <;> rfl
    · rfl

def volume (k m : ℕ) : Space k m [⋀^(Total k m)]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun i => LinearMap.proj (orientation k m i))

theorem volume_apply (v : Total k m → Space k m) :
    volume k m v = (Matrix.of fun i j => v i (orientation k m j)).det := rfl

section
variable {L J V : Type} [AddCommGroup V] [Module ℂ V]

omit [AddCommGroup V] [Module ℂ V] in
private theorem elim_update [DecidableEq L] [DecidableEq J]
    (v : L → V) (w : J → V) (i : L) (y : V) :
    Sum.elim (Function.update v i y) w =
      Function.update (Sum.elim v w) (.inl i) y := by
  funext j
  cases j <;> simp [Function.update_apply]

def fixRight [DecidableEq J] (A : V [⋀^(L ⊕ J)]→ₗ[ℂ] ℂ) (w : J → V) :
    V [⋀^L]→ₗ[ℂ] ℂ where
  toFun v := A (Sum.elim v w)
  map_update_add' := by intro _ v i x y; simp only [elim_update, A.map_update_add]
  map_update_smul' := by intro _ v i c x; simp only [elim_update, A.map_update_smul]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    exact A.map_eq_zero_of_eq (Sum.elim v w) (i := .inl i) (j := .inl j) h (by simpa)

theorem fixRight_apply [DecidableEq J] (A : V [⋀^(L ⊕ J)]→ₗ[ℂ] ℂ) (w : J → V) (v : L → V) :
    fixRight A w v = A (Sum.elim v w) := rfl

def evaluateExterior {n : ℕ} (A : V [⋀^Fin n]→ₗ[ℂ] ℂ) : ExteriorAlgebra ℂ V →ₗ[ℂ] ℂ :=
  liftAlternating fun i => if h : n = i then h ▸ A else 0

theorem evaluateExterior_apply {n : ℕ} (A : V [⋀^Fin n]→ₗ[ℂ] ℂ) (v : Fin n → V) :
    evaluateExterior A (ιMulti ℂ n v) = A v := by
  rw [evaluateExterior,liftAlternating_apply_ιMulti]
  simp

end

def contractVolume (v : Base k m → Space k m) :
    ExteriorAlgebra ℂ (Space k m) →ₗ[ℂ] ℂ :=
  evaluateExterior (AlternatingMap.domDomCongr finProdFinEquiv (fixRight (volume k m) v))

def pairRows (m : ℕ) (A : Fin k → Triple) (p : PairIndex k) := blockPair m A p.1 p.2

theorem contractVolume_power (A : Fin k → Triple) (v : Base k m → Space k m) :
    contractVolume v ((blockTensor m A)^k) =
      (k.factorial : ℂ) * volume k m (Sum.elim (pairRows m A) v) := by
  rw [blockTensor,power, map_nsmul, contractVolume, evaluateExterior_apply,
    AlternatingMap.domDomCongr_apply,fixRight_apply,nsmul_eq_mul]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  rfl

end NcCubic.Paper.Log
