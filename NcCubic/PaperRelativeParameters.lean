/- Polynomial parametrization, with a common interface for arbitrary
frames and frames normalized on a square pivot chart. -/
module
public import NcCubic.PaperRelativeVolume

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family Module BlockRank

abbrev Weight (k m : ℕ) := Fin (finrank ℂ (Allowed k m))
abbrev Free (σ : Type) (k m : ℕ) := σ ⊕ Weight k m
abbrev RingOf (σ : Type) (k m : ℕ) := MvPolynomial (Free σ k m) ℂ
abbrev Input (σ : Type) (k m : ℕ) := Free σ k m → ℂ

variable {N k m : ℕ} {σ : Type}
def allowedBasis (k m : ℕ) : Basis (Weight k m) ℂ (Allowed k m) := by
  have : Module.Free ℂ (Allowed k m) := Module.Free.of_divisionRing ℂ (Allowed k m)
  exact finBasis ℂ _

def input (z : σ → ℂ) (p : Allowed k m) : Input σ k m :=
  Sum.elim z ((allowedBasis k m).equivFun p)

def weights (x : Input σ k m) : Allowed k m :=
  (allowedBasis k m).equivFun.symm (x ∘ Sum.inr)

theorem weights_input (z : σ → ℂ) (p : Allowed k m) : weights (input z p) = p :=
  (allowedBasis k m).equivFun.symm_apply_apply p

variable (e : Fin N ≃ BlockIndex k m) (M : Square N (RingOf σ k m))

def model : Form N (RingOf σ k m) :=
  ∑ i, C (X (.inr i)) * substitute e M (pack k m (allowedBasis k m i))

def pull : Ambient N →ₐ[ℂ] RingOf σ k m := evaluate (model e M) (volume e M)

def value (x : Input σ k m) : Square N ℂ := (eval x).mapMatrix M

def cubic (x : Input σ k m) : CubicPolynomial N :=
  substitute e (value M x) (pack k m (weights x))

theorem cubic_degree (x : Input σ k m) : (cubic e M x).IsHomogeneous 3 :=
  substitute_degree e _ (pack_degree _)

theorem model_eval (x : Input σ k m) : map (eval x) (model e M) = cubic e M x := by
  let f := aeval (R := ℂ) x
  change mapAlgHom f _ = _
  rw [model,cubic,weights,Basis.equivFun_symm_apply,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,substitute_map,map_smul,map_smul,smul_eq_C_mul,mapAlgHom_apply,map_C]
  change C (eval x (X (.inr i))) * _ = _
  rw [eval_X]
  rfl

theorem evaluate_pull (x : Input σ k m) :
    (aeval x).comp (pull e M) = evaluate (cubic e M x) (volume e (value M x)) := by
  rw [pull,evaluate_base,volume_base]
  exact congrArg (fun F => evaluate F (volume e (value M x))) (model_eval e M x)

def atInput (x : Input σ k m) : Space N := point (cubic e M x) (volume e (value M x))

theorem atInput_mem (x : Input σ k m) (p : Ambient N) :
    p ∈ (atInput e M x).asIdeal ↔ eval x (pull e M p) = 0 := by
  change evaluate _ _ p = 0 ↔ _
  rw [← evaluate_pull]
  rfl

abbrev All (N : ℕ) := Fin N × Fin N

def universalMatrix (N k m : ℕ) : Square N (RingOf (All N) k m) :=
  Matrix.of fun i j => X (.inl (i,j))

theorem value_universal (A : Square N ℂ) (p : Allowed k m) :
    value (universalMatrix N k m) (input (fun ij => A ij.1 ij.2) p) = A := by
  ext i j
  simp [value,universalMatrix,input]

theorem full_range {F : CubicPolynomial N} (hF : F.IsHomogeneous 3)
    (hs : HasIsolatedGradientZero F) (hk : 1 ≤ k) {b : Frame N k m}
    (h : poisson F (volume e (columns e b))) :
    ∃ x, value (universalMatrix N k m) x = columns e b ∧
      cubic e (universalMatrix N k m) x = F := by
  obtain ⟨p,hp⟩ := (poisson_volume_iff e b hk hF hs).mp h
  refine ⟨input (fun ij => columns e b ij.1 ij.2) p,value_universal _ _,?_⟩
  rwa [cubic,value_universal,weights_input]

end NcCubic.Paper.Relative
