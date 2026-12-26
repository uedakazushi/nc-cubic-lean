/- A field-valued point in the closure of a product of Plücker cones
has an actual frame on each part. The proof works even if some of the
parts are at their cone vertices. -/
module
public import NcCubic.PaperFermatPlucker
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
variable {N : ℕ} {K : Type*} [Field K] [Algebra ℂ K]

/-- Cramer's coordinates with the pivot columns equal to the identity. -/
def normalFrame (x : Param N →ₐ[ℂ] K) (i : Triple N) : Frame N K :=
  fun a k => (x (u i))⁻¹ * x (u (Function.update i a k))

def patch (x : Param N →ₐ[ℂ] K) (i : Triple N) : Frame N K :=
  scale (x (u i)) (normalFrame x i)

theorem normalFrame_pivot (x : Param N →ₐ[ℂ] K) (i : Triple N) (h : x (u i) ≠ 0) (a b : Fin 3) :
    normalFrame x i a (i b) = if a = b then 1 else 0 := by
  by_cases he : a = b
  · subst b
    simp [normalFrame,h]
  · have hd : u (Function.update i a (i b)) = 0 :=
      u_repeat _ he (by simp [Ne.symm he])
    simp [normalFrame, he, hd]

theorem patch_plucker (x : Param N →ₐ[ℂ] K) (i j : Triple N) (h : x (u i) ≠ 0)
    (he : x (relation i j) = 0) : plucker (patch x i) j = x (u j) := by
  rw [relation_eval, sub_eq_zero] at he
  rw [patch, plucker_scale]
  let A := Matrix.of fun a b => x (u (Function.update i a (j b)))
  change x (u i) * Matrix.det ((x (u i))⁻¹ • A) = _
  change A.det = _ at he
  rw [Matrix.det_smul, Fintype.card_fin, he]
  field_simp

variable (ρ : Partition N)

theorem exists_part_frame (x : Param N →ₐ[ℂ] K) (h : coneIdeal ρ ≤ RingHom.ker x.toRingHom)
    (B : Part ρ) : ∃ v : Frame N K, ∀ i, Inside ρ B i → plucker v i = x (u i) := by
  by_cases hx : ∃ i, Inside ρ B i ∧ x (u i) ≠ 0
  · obtain ⟨i,hi,hx⟩ := hx
    exact ⟨patch x i, fun j hj => patch_plucker x i j hx (h (relation_mem ρ hi hj))⟩
  · push Not at hx
    refine ⟨0,?_⟩
    intro i hi
    rw [hx i hi]
    exact plucker_zero_column _ _ 0 (fun _ => rfl)

def combine {R : Type*} (v : Part ρ → Frame N R) : Frame N R :=
  fun a i => v (owner ρ i) a i

theorem combine_plucker {R : Type*} [CommRing R] (v : Part ρ → Frame N R)
    {B : Part ρ} {i : Triple N} (hi : Inside ρ B i) : plucker (combine ρ v) i = plucker (v B) i := by
  apply plucker_congr
  intro a b
  rw [combine, hi b]

/-- No field-valued points are introduced by taking the closed image. -/
theorem closed_image (x : Param N →ₐ[ℂ] K) :
    coneIdeal ρ ≤ RingHom.ker x.toRingHom ↔ ∃ v : Frame N K, frames ρ v = x := by
  constructor
  · intro h
    choose v hv using exists_part_frame ρ x h
    refine ⟨combine ρ v,?_⟩
    apply algHom_ext
    intro i
    by_cases hi : ∃ B, Inside ρ B i
    · obtain ⟨B,hB⟩ := hi
      rw [frames_in ρ _ hB, combine_plucker ρ v hB, hv B i hB]
    · rw [frames_out ρ _ hi]
      exact (show x (u i) = 0 from h (u_mem ρ hi)).symm
  · rintro ⟨v,rfl⟩
    exact coneIdeal_le ρ v

end NcCubic.Paper.Fermat
