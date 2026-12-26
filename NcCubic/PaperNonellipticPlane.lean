/- The whole affine plane, including its axes and origin, lies in the
Schouten zero scheme. The tangent space of the latter is exactly this plane. -/
module

public import NcCubic.PaperNonellipticNormal
public import NcCubic.PaperNonellipticTangent
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial

abbrev Two := MvPolynomial (Fin 2) ℂ

def project : Param →ₐ[ℂ] Two :=
  aeval ((planeMap (X (R := ℂ))) ∘ label.symm)

def includeAxes : Two →ₐ[ℂ] Param := aeval ![X (label 0), X (label 31)]

def planeIdeal : Ideal Param := RingHom.ker project.toRingHom

instance : planeIdeal.IsPrime := RingHom.ker_isPrime project.toRingHom

/-- The 33 transverse coordinate functions, in the column order of the minor. -/
def transverse (j : Slot) : Param := X (label (selectCol j))

theorem planeMap_transverse {R : Type*} [CommRing R] (v : Fin 2 → R) (j : Slot) :
    planeMap v (selectCol j) = 0 := by
  obtain ⟨h0,h31⟩ := (selectCol_exact (selectCol j)).mp ⟨j,rfl⟩
  simp [planeMap, h0, h31]

@[simp] theorem project_X (c : Col) :
    project (X (label c)) = planeMap (X (R := ℂ)) c := by simp [project]

@[simp] theorem project_transverse (j : Slot) : project (transverse j) = 0 := by
  rw [transverse, project_X, planeMap_transverse]

theorem project_include : project.comp includeAxes = AlgHom.id ℂ Two := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [includeAxes, planeMap]

theorem project_surjective : Function.Surjective project := fun p =>
  ⟨includeAxes p, DFunLike.congr_fun project_include p⟩

def planeEquiv : (Param ⧸ planeIdeal) ≃ₐ[ℂ] Two :=
  Ideal.quotientKerAlgEquivOfSurjective project_surjective

theorem planeIdeal_span : planeIdeal = Ideal.span (Set.range transverse) := by
  apply le_antisymm
  · let J := Ideal.span (Set.range transverse)
    let q := Ideal.Quotient.mkₐ ℂ J
    have h : q = (q.comp includeAxes).comp project := by
      apply MvPolynomial.algHom_ext
      intro i
      obtain ⟨c,rfl⟩ := label.surjective i
      by_cases h0 : c = 0
      · subst c
        simp [includeAxes, planeMap]
      by_cases h31 : c = 31
      · subst c
        simp [includeAxes, planeMap]
      obtain ⟨j,rfl⟩ := (selectCol_exact c).mpr ⟨h0,h31⟩
      change q (transverse j) = q (includeAxes (project (transverse j)))
      rw [project_transverse, map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
    intro x hx
    change project x = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [h, AlgHom.comp_apply, hx, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact project_transverse j

theorem atPoint_planeMap (w : Fin 2 → ℂ) : atPoint (planeMap w) = (aeval w).comp project := by
  apply MvPolynomial.algHom_ext
  intro i
  obtain ⟨c,rfl⟩ := label.surjective i
  rw [atPoint_X, AlgHom.comp_apply, project_X]
  by_cases h0 : c = 0
  · subst c
    simp [planeMap]
  by_cases h31 : c = 31
  · subst c
    simp [planeMap]
  obtain ⟨j,rfl⟩ := (selectCol_exact c).mpr ⟨h0,h31⟩
  rw [planeMap_transverse, planeMap_transverse, map_zero]

/-- Dense nonzero weights suffice for an ideal inclusion, because this
plane is a polynomial algebra. The ambient ideal is not radicalized. -/
theorem poissonIdeal_le_plane (ε : Kind) : poissonIdeal ε ≤ planeIdeal := by
  intro p hp
  change project p = 0
  have h : project p * X 0 * X 1 = 0 := by
    apply MvPolynomial.funext
    intro w
    simp only [map_mul, eval_X, map_zero]
    by_cases hh : ∀ s, w s ≠ 0
    · have ht : poissonIdeal ε ≤ RingHom.ker (atPoint (planeMap w)).toRingHom := by
        rw [poissonIdeal_atPoint, tensor_planeMap]
        exact member_jacobi ε w hh
      have he : atPoint (planeMap w) p = 0 := ht hp
      rw [atPoint_planeMap, AlgHom.comp_apply, aeval_eq_eval] at he
      rw [he, zero_mul, zero_mul]
    · push Not at hh
      obtain ⟨i,hi⟩ := hh
      fin_cases i <;> simp_all only [Fin.zero_eta, Fin.mk_one, mul_zero, zero_mul]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (X_ne_zero _))).resolve_right
    (X_ne_zero _)

theorem plane_jacobi (ε : Kind) (w : Fin 2 → ℂ) :
    SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients (cubic ε) (member w))) := by
  rw [← tensor_planeMap, ← poissonIdeal_atPoint, atPoint_planeMap]
  intro p hp
  have he : project p = 0 := poissonIdeal_le_plane ε hp
  change aeval w (project p) = 0
  rw [he, map_zero]

theorem tangent_eq (ε : Kind) (v : Col → ℂ) :
    poissonIdeal ε ≤ RingHom.ker (atJet v).toRingHom ↔ v ∈ plane ℂ := by
  refine ⟨tangent_le ε v, ?_⟩
  rw [← plane_range, LinearMap.mem_range]
  rintro ⟨w,rfl⟩
  apply le_trans (poissonIdeal_le_plane ε)
  rw [planeIdeal_span, Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  change atJet (planeMap w) (X (label (selectCol j))) = 0
  rw [atJet_X, v₀, planeMap_transverse, planeMap_transverse, jet_zero]

theorem tangent_tensor (ε : Kind) (v : Col → ℂ) :
    poissonIdeal ε ≤ RingHom.ker (atJet v).toRingHom ↔ tensor v ∈ L := by
  rw [tangent_eq, ← linearization_ker ε, LinearMap.mem_ker,
    ← LinearMap.comp_apply, linearization_comp, ← LinearMap.mem_ker, complex_kernel]

end NcCubic.Paper.Nonelliptic
