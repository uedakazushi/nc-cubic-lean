/- Smoothness and relative dimension from the affine chart cover. -/
module
public import NcCubic.PaperRelativePGLMatrixChart
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Algebra
open RelativeGroup (Entry)
variable {N : ℕ}

theorem chart_standard (i j : Entry N) :
    IsStandardSmoothOfRelativeDimension (N^2 - 1) ℂ (MixedChart i j) := by
  have : IsStandardSmoothOfRelativeDimension (Nat.card (Other i)) ℂ (FreeRing i) :=
    IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ _
  have : IsStandardSmoothOfRelativeDimension 0 (FreeRing i) (FreeChart i j) :=
    IsStandardSmoothOfRelativeDimension.localization_away (delta i j)
  have h : IsStandardSmoothOfRelativeDimension (0 + Nat.card (Other i)) ℂ (FreeChart i j) :=
    IsStandardSmoothOfRelativeDimension.trans (Nat.card (Other i)) 0 ℂ (FreeRing i) (FreeChart i j)
  have he : 0 + Nat.card (Other i) = N^2 - 1 := by
    simp [Other,Entry,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,pow_two]
  rw [he] at h
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv (N^2 - 1) (chart i j).symm

def slots (N : ℕ) : Set (RingOf N) := Set.range (fun ij : Entry N × Entry N => slot ij.1 ij.2)

theorem slots_span (hN : 0 < N) : Ideal.span (slots N) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  let a : Fin N := ⟨0,hN⟩
  have hu : ∑ b, slot (a,b) (a,b) = 1 := by
    simpa only [slot,ite_true] using (coordinates N).property.trace a a
  rw [← hu]
  exact Ideal.sum_mem _ fun b _ => Ideal.subset_span ⟨((a,b),(a,b)),rfl⟩

theorem locally_standard (hN : 0 < N) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (N^2 - 1))
      (algebraMap ℂ (RingOf N)) := by
  refine ⟨slots N,slots_span hN,?_⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  dsimp only
  rw [← IsScalarTower.algebraMap_eq,RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact chart_standard i j

theorem smooth (hN : 0 < N) : Algebra.Smooth ℂ (RingOf N) := by
  rw [← RingHom.smooth_algebraMap,RingHom.smooth_iff_locally_isStandardSmooth]
  obtain ⟨s,hs,h⟩ := locally_standard hN
  exact ⟨s,hs,fun t ht => (h t ht).isStandardSmooth⟩

theorem finiteType (N : ℕ) : Algebra.FiniteType ℂ (RingOf N) :=
  Algebra.FiniteType.quotient ℂ (relations N)

end NcCubic.Paper.RelativePGL
