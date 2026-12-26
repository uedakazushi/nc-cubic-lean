/- Depth estimates for the cone, finite direct sums, and the tensor
powers of the differentials. All depths are taken in the polynomial
ring at its homogeneous maximal ideal. -/
module

public import NcCubic.PaperZeroCIHartogs
public import StacksFrontier.RingTheory.Depth.ShortExact
public import Mathlib.LinearAlgebra.Prod

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open RingTheory.Sequence
variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem depth_quot (rs : List R) (hm : ∀ x ∈ rs, x ∈ I) (hr : IsWeaklyRegular M rs) :
    Module.depth R I (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) + rs.length =
      Module.depth R I M := by
  induction rs generalizing M with
  | nil =>
    rw [Module.depth_eq_depth_of_linearEquiv I
      (Submodule.quotEquivOfEqBot _ (by simp [Ideal.ofList]))]
    simp
  | cons x rs ih =>
    obtain ⟨hx,hr⟩ := (isWeaklyRegular_cons_iff M x _).mp hr
    rw [Module.depth_eq_depth_of_linearEquiv I
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs),
      List.length_cons,Nat.cast_add,Nat.cast_one,← add_assoc,ih
        (fun y hy => hm _ (List.mem_cons_of_mem _ hy)) hr]
    exact (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append I M).1
      x (hm _ (List.mem_cons_self ..)) hx

omit [IsNoetherianRing R] [Module.Finite R M] in
def splitFun (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    (Fin (k+1) → M) ≃ₗ[R] M × (Fin k → M) where
  toFun v := (v 0,fun i => v i.succ)
  invFun v := Fin.cons v.1 v.2
  left_inv v := by ext i; cases i using Fin.cases <;> simp
  right_inv v := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem depth_sum (k : ℕ) : Module.depth R I M ≤ Module.depth R I (Fin k → M) := by
  induction k with
  | zero =>
    have he : I • (⊤ : Submodule R (Fin 0 → M)) = ⊤ := Subsingleton.elim _ _
    nth_rw 2 [Module.depth]
    rw [ite_eq_left he]
    exact le_top
  | succ k ih =>
    rw [Module.depth_eq_depth_of_linearEquiv I (splitFun R M k)]
    have h : Function.Exact (LinearMap.inl R M (Fin k → M)) (LinearMap.snd R M (Fin k → M)) := by
      rintro ⟨x,y⟩
      simp [eq_comm]
    exact (le_min le_rfl ih).trans (Module.min_depth_le_depth_of_exact I h
      LinearMap.inl_injective LinearMap.snd_surjective).1

theorem depth_step {k l : ℕ} {N : Type} [AddCommGroup N] [Module R N]
    (f : (Fin k → M) →ₗ[R] (Fin l → M)) (g : (Fin l → M) →ₗ[R] N)
    (he : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.depth R I M - 1 ≤ Module.depth R I N := by
  have h := (Module.min_depth_le_depth_of_exact I he hf hg).2.1
  exact (le_min ((tsub_le_self).trans (depth_sum I l)) (tsub_le_tsub_right (depth_sum I k) _)).trans h

end NcCubic.Paper.LowTwist
