/- One simultaneous frame on the coordinate parts defines the sum
of the Plücker cones. The parameters used by different parts are disjoint. -/
module

public import NcCubic.PaperFermatParameters
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial Geometry.KoszulCoordinates
open JacobiEquations (parametersEquiv)

variable {N : ℕ} (ρ : Partition N) {R S : Type*} [CommRing R] [CommRing S]

def Inside (B : Part ρ) (i : Triple N) : Prop := ∀ a, owner ρ (i a) = B

theorem inside_pivot (B : Part ρ) : Inside ρ B (pivot ρ B) := pivot_owner ρ B

theorem Inside.update {B : Part ρ} {i : Triple N} (hi : Inside ρ B i)
    (a : Fin 3) {k : Fin N} (hk : owner ρ k = B) : Inside ρ B (Function.update i a k) := by
  intro b
  by_cases h : b = a
  · subst b
    simpa using hk
  · simpa [h] using hi b

/-- Mask the frame to keep only its coordinates in one part. -/
def mask (B : Part ρ) (v : Frame N R) : Frame N R :=
  fun a i => if owner ρ i = B then v a i else 0

theorem mask_in (B : Part ρ) (v : Frame N R) {i : Triple N} (hi : Inside ρ B i) :
    plucker (mask ρ B v) i = plucker v i := by
  unfold Inside at hi
  simp [plucker, mask, hi]

theorem mask_out (B : Part ρ) (v : Frame N R) {i : Triple N} (hi : ¬Inside ρ B i) :
    plucker (mask ρ B v) i = 0 := by
  unfold Inside at hi
  push Not at hi
  obtain ⟨a,ha⟩ := hi
  exact plucker_zero_column _ _ a (by simp [mask,ha])

variable [Algebra ℂ R] [Algebra ℂ S]

/-- The sum of one arbitrary decomposable exterior tensor per part. -/
def frames (v : Frame N R) : Param N →ₐ[ℂ] R :=
  (parametersEquiv N ℂ R).symm
    (∑ B : Part ρ, exteriorPower.ιMulti R 3 (mask ρ B v))

theorem frames_u (v : Frame N R) (i : Triple N) :
    frames ρ v (u i) = ∑ B : Part ρ, plucker (mask ρ B v) i := by
  rw [u_eval, frames, Equiv.apply_symm_apply, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => coefficient_ιMulti _ _)

theorem frames_in (v : Frame N R) {B : Part ρ} {i : Triple N} (hi : Inside ρ B i) :
    frames ρ v (u i) = plucker v i := by
  rw [frames_u, Finset.sum_eq_single B, mask_in ρ B v hi]
  · intro C _ h
    apply mask_out
    intro ht
    exact h ((ht 0).symm.trans (hi 0))
  · simp

theorem frames_out (v : Frame N R) {i : Triple N} (hi : ¬∃ B, Inside ρ B i) :
    frames ρ v (u i) = 0 := by
  rw [frames_u]
  exact Finset.sum_eq_zero (fun B _ => mask_out _ _ _ (fun h => hi ⟨B,h⟩))

theorem frames_map (v : Frame N R) (g : R →ₐ[ℂ] S) :
    g.comp (frames ρ v) = frames ρ (fun a b => g (v a b)) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply]
  by_cases h : ∃ B, Inside ρ B i
  · obtain ⟨B,h⟩ := h
    rw [frames_in ρ v h, frames_in ρ _ h]
    exact map_plucker g.toRingHom _ _
  · rw [frames_out ρ v h, frames_out ρ _ h, map_zero]

def genericFrame (N : ℕ) : Frame N (FrameAlgebra N) := fun a b => X (a,b)

def parametrization : Param N →ₐ[ℂ] FrameAlgebra N := frames ρ (genericFrame N)

theorem specialize (v : Frame N R) :
    (aeval (Function.uncurry v)).comp (parametrization ρ) = frames ρ v := by
  rw [parametrization, frames_map]
  simp [genericFrame]

def coneIdeal : Ideal (Param N) := RingHom.ker (parametrization ρ).toRingHom

instance : (coneIdeal ρ).IsPrime := RingHom.ker_isPrime _

theorem coneIdeal_le (v : Frame N R) :
    coneIdeal ρ ≤ RingHom.ker (frames ρ v).toRingHom := by
  intro x hx
  change parametrization ρ x = 0 at hx
  change frames ρ v x = 0
  rw [← specialize, AlgHom.comp_apply, hx, map_zero]

theorem coneIdeal_iff (x : Param N) :
    x ∈ coneIdeal ρ ↔ ∀ v : Frame N ℂ, frames ρ v x = 0 := by
  refine ⟨fun hx v => coneIdeal_le ρ v hx,fun h => ?_⟩
  change parametrization ρ x = 0
  apply MvPolynomial.funext
  intro w
  have he := h (Function.curry w)
  rw [← specialize, AlgHom.comp_apply, Function.uncurry_curry, aeval_eq_eval] at he
  rw [map_zero]
  exact he

end NcCubic.Paper.Fermat
