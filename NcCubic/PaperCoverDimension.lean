/-
The dimension comparison on an open cover follows the method of the pinned
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Dimension/Basic.lean (Apache-2.0).
Here the standard opens are replaced by their finite flat inverse images.
-/
module

public import NcCubic.PaperCoverProjection
public import StacksFrontier.Topology.Dimension.Krull

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
open Stacks.HomogeneousIdeal (quotientGrading)
open Stacks.SymmetricAway (X_mem_homogeneousSubmodule_one chartRing)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ τ : Type} [Finite τ] {u : τ → σ} {I : GrIdeal σ} {d : ℕ}

namespace FiniteFlatProjection

theorem dimension_chart (h : FiniteFlatProjection u I d) (hd : 0 < d) (i : τ) :
    topologicalKrullDim ((parameterOpen u I i : Set (locus I))) =
      ((Nat.card τ - 1 : ℕ) : WithBot ℕ∞) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let _ : Nontrivial (chartRing ℂ i) := inferInstance
  let f := gradedParameters u I
  let e : ((parameterOpen u I i : Set (locus I))) ≃ₜ
      PrimeSpectrum (Away (quotientGrading I) (f (X i))) :=
    (Proj.basicOpenIsoSpec (quotientGrading I) (f (X i))
      (GradedRingHom.map_mem f (X_mem_homogeneousSubmodule_one i)) Nat.one_pos).hom.homeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (h.rank i).ringKrullDim.trans (Stacks.ProjectiveSpace.ringKrullDim_chartRing i)

theorem dimension [Nonempty τ] (h : FiniteFlatProjection u I d) (hd : 0 < d) :
    topologicalKrullDim (locus I) = ((Nat.card τ - 1 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_localKrullDim]
    refine iSup_le fun x => ?_
    obtain ⟨i,hi⟩ := h.no_base x
    refine le_trans ?_ (h.dimension_chart hd i).le
    exact iInf_le_of_le (parameterOpen u I i : Set _) (iInf_le_of_le (parameterOpen u I i).2
      (iInf_le _ hi))
  · obtain ⟨i⟩ := ‹Nonempty τ›
    rw [← h.dimension_chart hd i]
    exact topologicalKrullDim_subspace_le (locus I) (parameterOpen u I i : Set _)

theorem nonempty_iff (h : FiniteFlatProjection u I d) (hd : 0 < d) :
    Nonempty (locus I) ↔ Nonempty τ := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨i,_⟩ := h.no_base x
    exact ⟨i⟩
  · intro hτ
    by_contra he
    have ha := (topologicalKrullDim_eq_bot_iff_isEmpty (locus I)).mpr (not_nonempty_iff.mp he)
    rw [h.dimension hd] at ha
    exact WithBot.coe_ne_bot ha

end FiniteFlatProjection

end NcCubic.Paper.CriticalCover
