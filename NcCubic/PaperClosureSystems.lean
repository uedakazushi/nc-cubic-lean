/- The two complete-intersection systems of A-v66. In the positive-centre
case we reduce to the subspace u = ct. In the centre-free case the first
block cubic serves as the common scaling coordinate. -/
module
public import NcCubic.PaperClosureLinear
public import NcCubic.JoinSystem
public import NcCubic.PaperCoverBlocks
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open BlockRank MvPolynomial Join CriticalCover
open Geometry.CanonicalHypersurface (smooth_iff_isolated_gradient)
open PlaneGradient (restrict)
variable {k m : ℕ}

def planes (f : Potentials k m) (s : Fin k) := restrict (f s)

theorem plane_curves {f : Potentials k m} (h : SmoothPlanes f) (s : Fin k) :
    Curve (planes f s) (planes f s) := by
  obtain ⟨hd,hn,hs⟩ := h.2 s
  have hi := (smooth_iff_isolated_gradient (n := 1) _ hd hn).mp hs
  exact ⟨CubicLocus.prime_cubic (by simp) hd hi,⟨3,by decide,hd⟩,dvd_refl _,
    fun he => (hn he).elim⟩

def linear (k : ℕ) (c : Fin (m+1) → ℂ) : Space k 1 →ₗ[ℂ] Space k (m+1) :=
  LinearMap.pi (Sum.elim (fun si => LinearMap.proj (.inl si))
    (fun j => c j • LinearMap.proj (.inr 0)))

theorem linear_active (c : Fin (m+1) → ℂ) (x : Space k 1) (s : Fin k) (i : Fin 3) :
    linear k c x (.inl (s,i)) = x (.inl (s,i)) := rfl

theorem linear_center (c : Fin (m+1) → ℂ) (x : Space k 1) (j : Fin (m+1)) :
    linear k c x (.inr j) = c j * x (.inr 0) := rfl

theorem linear_injective (k : ℕ) {c : Fin (m+1) → ℂ} (hc : c 0 = 1) :
    Function.Injective (linear k c) := by
  intro x y he
  funext j
  rcases j with si | j
  · exact congrFun he (.inl si)
  · obtain rfl := Fin.eq_zero j
    simpa [linear_center,hc] using congrFun he (.inr 0)

theorem linear_range {x : Space k (m+1)} {c : Fin (m+1) → ℂ}
    (h : ∀ j, x (.inr j) = c j * x (.inr 0)) : x ∈ (linear k c).range := by
  refine ⟨Sum.elim (fun si => x (.inl si)) (fun _ => x (.inr 0)),?_⟩
  funext j
  cases j with
  | inl => rfl
  | inr j => exact (h j).symm

def centerEquations (f : Potentials k (m+1)) (c : Fin (m+1) → ℂ) (d : Fin k → ℂ)
    (s : Fin k) : Poly k 1 :=
  pull (linear k c) (part f s) - C (d s) * X (.inr 0)^3

theorem center_eval (f : Potentials k (m+1)) (c : Fin (m+1) → ℂ) (d : Fin k → ℂ)
    (s : Fin k) (x : Space k 1) :
    eval x (centerEquations f c d s) = eval (linear k c x) (part f s) - d s * x (.inr 0)^3 := by
  rw [centerEquations,map_sub,eval_pull,map_mul,eval_C,map_pow,eval_X]

theorem center_mod (f : Potentials k (m+1)) (c : Fin (m+1) → ℂ) (d : Fin k → ℂ)
    (s : Fin k) :
    X (.inr 0) ∣ centerEquations f c d s - rename (slot s) (planes f s) := by
  apply CubicLocus.dvd_of_vanish_on_cone ((Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime)
  intro x hx
  rw [eval_X] at hx
  rw [map_sub,center_eval,hx,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero,sub_eq_zero,
    part,eval_rename,eval_rename]
  symm
  refine eval_restrict (f s) ((linear k c x) ∘ blockVariable s) ?_
  intro j
  exact (linear_center c x j).trans (by rw [hx,mul_zero])

theorem center_system {f : Potentials k (m+1)} (h : SmoothPlanes f)
    (c : Fin (m+1) → ℂ) (d : Fin k → ℂ) :
    AtInfinity (centerEquations f c d) (X (.inr 0)) := by
  let o : Constraints (Finset.univ : Finset (Fin k)) 1 := .inr (.inr 0)
  let e : Fin k ↪ Constraints Finset.univ 1 :=
    ⟨fun i => .inl ⟨i,Finset.mem_univ i⟩,by intro i j he; simpa using he⟩
  have hi := independent Finset.univ 1 (plane_curves h)
  refine specialization hi o e (fun i => Sum.inl_ne_inr) _ ?_ (center_mod f c d)
  intro s
  have hd : (pull (linear k c) (part f s)).IsHomogeneous 3 :=
    (gradedPull (linear k c)).map_mem (show part f s ∈ homogeneousSubmodule _ ℂ 3 from
      (h.1 s).rename_isHomogeneous)
  have ht : ((X (.inr 0) : Poly k 1)^3).IsHomogeneous 3 := by
    simpa using (isHomogeneous_X ℂ (Sum.inr (0 : Fin 1) : BlockIndex k 1)).pow 3
  exact hd.sub (ht.C_mul _)

def pureEquations (f : Potentials (k+1) 0) (d : Fin (k+1) → ℂ) (s : Fin k) :
    Poly (k+1) 0 := part f s.succ - C (d s.succ) * part f 0

theorem pure_eval (f : Potentials (k+1) 0) (d : Fin (k+1) → ℂ) (s : Fin k)
    (x : Space (k+1) 0) :
    eval x (pureEquations f d s) = eval x (part f s.succ) - d s.succ * eval x (part f 0) := by
  rw [pureEquations,map_sub,map_mul,eval_C]

theorem pure_part (f : Potentials k 0) (s : Fin k) :
    rename (slot (m := 0) s) (planes f s) = part f s := by
  apply MvPolynomial.funext
  intro x
  rw [part,eval_rename,eval_rename]
  exact eval_restrict (f s) (x ∘ blockVariable s) (fun j => Fin.elim0 j)

theorem pure_system {f : Potentials (k+1) 0} (h : SmoothPlanes f)
    (d : Fin (k+1) → ℂ) : AtInfinity (pureEquations f d) (part f 0) := by
  let o : Constraints (Finset.univ : Finset (Fin (k+1))) 0 := .inl ⟨0,Finset.mem_univ _⟩
  let e : Fin k ↪ Constraints (Finset.univ : Finset (Fin (k+1))) 0 :=
    ⟨fun i => .inl ⟨i.succ,Finset.mem_univ _⟩,by intro i j he; simpa using he⟩
  have hi := independent Finset.univ 0 (plane_curves h)
  rw [← pure_part f 0]
  refine specialization hi o e (fun i he => Fin.succ_ne_zero i (congrArg Subtype.val (Sum.inl.inj he))) _ ?_ ?_
  · intro i
    have hs (j : Fin (k+1)) : (part f j).IsHomogeneous 3 := (h.1 j).rename_isHomogeneous
    exact (hs i.succ).sub ((hs 0).C_mul _)
  · intro i
    change rename (slot 0) (planes f 0) ∣
      pureEquations f d i - rename (slot i.succ) (planes f i.succ)
    rw [pure_part,pure_part,pureEquations]
    exact ⟨- C (d i.succ),by ring⟩

end NcCubic.Paper.Closure
