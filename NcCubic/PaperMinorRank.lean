/- Exact rank and kernel over the integers and the complex numbers. -/
module

public import NcCubic.PaperMinorLinearization
public import NcCubic.PaperMinorCertificate
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace NcCubic.Paper.Nonelliptic
open Module

section LinearAlgebra

variable {R : Type*} [CommRing R] [IsDomain R]

def plane (R : Type*) [CommRing R] : Submodule R (Col → R) :=
  Submodule.span R {Pi.single 0 1, Pi.single 31 1}

def planeMap : (Fin 2 → R) →ₗ[R] (Col → R) where
  toFun v := v 0 • Pi.single 0 1 + v 1 • Pi.single 31 1
  map_add' := by intro v w; simp only [Pi.add_apply, add_smul]; exact add_add_add_comm _ _ _ _
  map_smul' := by intro c v; simp [smul_add, mul_smul]

omit [IsDomain R] in
theorem planeMap_injective : Function.Injective (planeMap (R := R)) := by
  intro v w h
  funext i
  fin_cases i
  · simpa [planeMap, Pi.single_apply] using congrFun h 0
  · simpa [planeMap, Pi.single_apply] using congrFun h 31

omit [IsDomain R] in
theorem plane_range : LinearMap.range (planeMap (R := R)) = plane R := by
  ext v
  rw [plane, Submodule.mem_span_pair, LinearMap.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x 0,x 1,rfl⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨![x,y],rfl⟩

theorem plane_rank : finrank R (plane R) = 2 := by
  rw [← plane_range, LinearMap.finrank_range_of_inj planeMap_injective, finrank_pi,
    Fintype.card_fin]

variable (M : Matrix Row Col R)

omit [IsDomain R] in
theorem submatrix_apply (s : Slot → Row) (hz : ∀ r, M r 0 = 0 ∧ M r 31 = 0)
    (v : Col → R) :
    (M.submatrix s selectCol).mulVec (v ∘ selectCol) = M.mulVec v ∘ s := by
  funext i
  let f : Col → R := fun c => M (s i) c * v c
  change ∑ j : Slot, f (selectCol j) = ∑ j, f j
  rw [← Finset.sum_image selectCol_mono.injective.injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp only [Finset.mem_image, Finset.mem_univ, true_and, selectCol_exact] at hj
  by_cases h : j = 0
  · rw [h]
    simp [f, (hz (s i)).1]
  have hj' : j = 31 := by_contra fun hne => hj ⟨h,hne⟩
  rw [hj']
  simp [f, (hz (s i)).2]

theorem ker_of_minor (s : Slot → Row) (hz : ∀ r, M r 0 = 0 ∧ M r 31 = 0)
    (hd : (M.submatrix s selectCol).det ≠ 0) :
    LinearMap.ker M.mulVecLin = plane R := by
  apply le_antisymm
  · intro v hv
    have he : M.mulVec v = 0 := hv
    have ht : v ∘ selectCol = 0 := by
      apply Matrix.mulVec_injective_of_det_ne_zero hd
      rw [submatrix_apply M s hz, he, Matrix.mulVec_zero]
      rfl
    rw [plane, Submodule.mem_span_pair]
    refine ⟨v 0, v 31, ?_⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    by_cases hi' : i = 31
    · subst i
      simp
    obtain ⟨j, hj⟩ := (selectCol_exact i).mpr ⟨hi,hi'⟩
    have h0 : v i = 0 := hj ▸ congrFun ht j
    simp [hi, hi', h0]
  · apply Submodule.span_le.mpr
    intro v hv
    rcases hv with (rfl | h)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      exact funext fun r => (hz r).1
    · rcases Set.mem_singleton_iff.mp h with rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      exact funext fun r => (hz r).2

theorem rank_of_ker (hk : LinearMap.ker M.mulVecLin = plane R) : M.rank = 33 := by
  have he := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hk, plane_rank, finrank_pi, Fintype.card_fin] at he
  unfold Matrix.rank
  omega

end LinearAlgebra

theorem integer_kernel (ε : Kind) : LinearMap.ker (matrix ε).mulVecLin = plane ℤ :=
  ker_of_minor _ (selectRow ε) (zero_columns ε) (det_minor_ne_zero ε)

theorem integer_rank (ε : Kind) : (matrix ε).rank = 33 := rank_of_ker _ (integer_kernel ε)

theorem complex_kernel (ε : Kind) : LinearMap.ker (complexMatrix ε).mulVecLin = plane ℂ := by
  apply ker_of_minor _ (selectRow ε)
  · intro r
    simp [complexMatrix, (zero_columns ε r).1, (zero_columns ε r).2]
  · have h := Int.cast_ne_zero (α := ℂ) |>.mpr (det_minor_ne_zero ε)
    rw [Int.cast_det] at h
    exact h

theorem complex_rank (ε : Kind) : (complexMatrix ε).rank = 33 := rank_of_ker _ (complex_kernel ε)

def L : Submodule ℂ (Trivector 7) := Submodule.span ℂ {volume 0, volume 31}

theorem tensor_kernel (ε : Kind) :
    Submodule.map tensor (LinearMap.ker (complexMatrix ε).mulVecLin) = L := by
  rw [complex_kernel, plane, Submodule.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, tensor_basis, L]

end NcCubic.Paper.Nonelliptic
