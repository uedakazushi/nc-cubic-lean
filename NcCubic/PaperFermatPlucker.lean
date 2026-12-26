/- Determinantal tests on the product of Plücker cones. These suffice
both to recover frames and to distinguish merged coordinate partitions. -/
module
public import NcCubic.PaperFermatParametrization
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial Geometry.KoszulCoordinates
variable {N : ℕ} {R : Type*} [CommRing R]

theorem plucker_congr {v w : Frame N R} (i : Triple N) (h : ∀ a b, v a (i b) = w a (i b)) :
    plucker v i = plucker w i :=
  congrArg Matrix.det (Matrix.ext h)

def scale (t : R) (v : Frame N R) : Frame N R := fun a i => (if a = 0 then t else 1) * v a i

theorem plucker_scale (t : R) (v : Frame N R) (i : Triple N) :
    plucker (scale t v) i = t * plucker v i := by
  have h := Matrix.det_mul_column (fun a : Fin 3 => if a = 0 then t else 1)
    (Matrix.of (fun a b => v a (i b)))
  simpa [plucker, scale, Fin.prod_univ_three] using h

def unitFrame (R : Type*) [CommRing R] (i : Triple N) : Frame N R :=
  fun a j => if j = i a then 1 else 0

theorem plucker_unitFrame (R : Type*) [CommRing R] (i : Triple N) (hi : Function.Injective i) :
    plucker (unitFrame R i) i = 1 := by
  have h : Matrix.of (fun a b => unitFrame R i a (i b)) = 1 := by
    ext a b
    simp [unitFrame, hi.eq_iff, Matrix.one_apply, eq_comm]
  rw [plucker,h,Matrix.det_one]

theorem u_repeat (i : Triple N) {a b : Fin 3} (h : a ≠ b) (he : i a = i b) : u i = 0 := by
  rw [u_eq]
  apply Finset.sum_eq_zero
  intro s _
  have hz : coefficient i (JacobiEquations.basis N ℂ s) = 0 := by
    rw [JacobiEquations.basis,exteriorPower.basis_apply,exteriorPower.ιMulti_family,coefficient_ιMulti]
    exact plucker_repeat _ _ h he
  rw [hz,map_zero,zero_mul]

def relation (i j : Triple N) : Param N :=
  plucker (fun a k => u (Function.update i a k)) j - u i ^ 2 * u j

theorem relation_eval [Algebra ℂ R] (x : Param N →ₐ[ℂ] R) (i j : Triple N) :
    x (relation i j) =
      plucker (fun a k => x (u (Function.update i a k))) j - x (u i) ^ 2 * x (u j) := by
  rw [relation, map_sub, map_mul, map_pow]
  exact congrArg (· - _) (map_plucker x.toRingHom _ _)

variable (ρ : Partition N)

theorem u_not_mem {B : Part ρ} {i : Triple N} (hi : Inside ρ B i)
    (hinj : Function.Injective i) : u i ∉ coneIdeal ρ := by
  intro h
  have hz := (coneIdeal_iff ρ _).mp h (unitFrame ℂ i)
  rw [frames_in ρ _ hi, plucker_unitFrame _ _ hinj] at hz
  exact one_ne_zero hz

theorem u_mem {i : Triple N} (hi : ¬∃ B, Inside ρ B i) : u i ∈ coneIdeal ρ :=
  frames_out ρ _ hi

theorem relation_mem {B : Part ρ} {i j : Triple N} (hi : Inside ρ B i)
    (hj : Inside ρ B j) : relation i j ∈ coneIdeal ρ := by
  rw [coneIdeal_iff]
  intro v
  rw [relation_eval, frames_in ρ v hi, frames_in ρ v hj, sub_eq_zero, ← cramer_plucker]
  apply plucker_congr
  intro a b
  exact frames_in ρ v (Inside.update ρ hi a (hj b))

theorem relation_not_mem {B C : Part ρ} {i j : Triple N}
    (hi : Inside ρ B i) (hj : Inside ρ C j) (hne : B ≠ C)
    (h1 : Function.Injective i) (h2 : Function.Injective j) :
    relation i j ∉ coneIdeal ρ := by
  intro h
  have hz : parametrization ρ (relation i j) = 0 := h
  rw [relation_eval, sub_eq_zero] at hz
  have he : plucker (fun a k => parametrization ρ (u (Function.update i a k))) j = 0 := by
    apply plucker_zero_column _ _ 0
    intro a
    change u (Function.update i a (j 0)) ∈ coneIdeal ρ
    apply u_mem
    rintro ⟨D,hD⟩
    obtain ⟨b,hb⟩ := exists_ne a
    have ha := hD a
    have hb' := hD b
    rw [Function.update_self, hj 0] at ha
    rw [Function.update_of_ne hb, hi b] at hb'
    exact hne (hb'.trans ha.symm)
  have hn : parametrization ρ (u i) ^ 2 * parametrization ρ (u j) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (show parametrization ρ (u i) ≠ 0 from u_not_mem ρ hi h1))
      (show parametrization ρ (u j) ≠ 0 from u_not_mem ρ hj h2)
  exact hn (hz.symm.trans he)

end NcCubic.Paper.Fermat
