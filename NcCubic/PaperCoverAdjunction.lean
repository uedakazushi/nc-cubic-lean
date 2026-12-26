/-
Adjunction for homogeneous complete intersections using the sheafification
of the graded Ext module Ext^c_S(S/I,S(-N)). The differential calculation
uses the contraction formula of the pinned StacksFrontier/RingTheory/Koszul
(see also BaseChange.lean, Apache-2.0).
-/
module

public import NcCubic.PaperCoverExtGrading
public import StacksFrontier.RingTheory.Sequence.Regular.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial AlgebraicGeometry Koszul CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.HomogeneousIdeal (quotientGrading)
open Adjunction
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} {I : GrIdeal σ} {ds : List ℕ}

/-- A homogeneous complete intersection presentation with its ordered degrees. -/
structure Presentation (I : GrIdeal σ) (ds : List ℕ) where
  n : ℕ
  forms : Fin n → Ambient σ
  degrees : Fin n → ℕ
  degreeList : List.ofFn degrees = ds
  homogeneous : ∀ i, 0 < degrees i ∧ (forms i).IsHomogeneous (degrees i)
  ideal : Ideal.span (Set.range forms) = I.toIdeal
  regular : RingTheory.Sequence.IsRegular (Ambient σ) (List.ofFn forms)

theorem CompleteIntersection.presentation (h : CompleteIntersection I ds) :
    Nonempty (Presentation I ds) := by
  obtain ⟨fs,hds,hh,hi,hr⟩ := h
  refine ⟨⟨fs.length, Prod.fst ∘ fs.get, Prod.snd ∘ fs.get, ?_, ?_, ?_, ?_⟩⟩
  · rw [← List.map_ofFn, List.ofFn_get, hds]
  · intro i
    exact hh (fs.get i) (fs.get_mem i)
  · rw [← Ideal.ofList_ofFn, ← List.map_ofFn, List.ofFn_get, hi]
  · rw [← List.map_ofFn, List.ofFn_get]
    exact hr

namespace Presentation

variable (P : Presentation I ds)

theorem koszul : IsKoszulRegular P.forms :=
  (isKoszulRegularOn_and_isKoszulRegular_of_regular (M := Ambient σ)).2.2 P.regular

def projectiveResolution :=
  Adjunction.resolution P.forms P.koszul

theorem length : P.n = ds.length := by simpa using congrArg List.length P.degreeList

theorem weight : (∑ i, P.degrees i) = ds.sum := by
  simpa only [List.sum_ofFn] using congrArg List.sum P.degreeList

def wedge {q : ℕ} (v : Fin q → Fin P.n) : ⋀[Ambient σ]^q (Fin P.n → Ambient σ) :=
  exteriorPower.ιMulti (Ambient σ) q (Pi.basisFun (Ambient σ) (Fin P.n) ∘ v)

/-- On basis wedges the differential is homogeneous of degree zero, with
the i-th generator placed in the degree of its equation. -/
theorem differential {q : ℕ} (v : Fin (q+1) → Fin P.n) :
    ∃ a : Fin (q+1) → Ambient σ,
      Koszul.d (seqDual P.forms) q (P.wedge v) =
        ∑ i, a i • P.wedge (v ∘ i.succAbove) ∧
      ∀ i, (a i).IsHomogeneous (P.degrees (v i)) ∧
        P.degrees (v i) + ∑ j, P.degrees (v (i.succAbove j)) =
          ∑ j, P.degrees (v j) := by
  refine ⟨fun i => (-1 : Ambient σ) ^ i.val * P.forms (v i), ?_, ?_⟩
  · apply Subtype.ext
    rw [wedge, d_apply_coe, exteriorPower.ιMulti_apply_coe, contraction_ιMulti, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wedge, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, Function.comp_apply,
      Pi.basisFun_apply, seqDual_single]
    rfl
  · intro i
    refine ⟨?_,(Fin.sum_univ_succAbove (fun j => P.degrees (v j)) i).symm⟩
    have hn : IsHomogeneous (-1 : Ambient σ) 0 :=
      (mem_homogeneousSubmodule _ _).mp (Submodule.neg_mem _
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one _ _)))
    simpa using (hn.pow i.val).mul (P.homogeneous (v i)).2

theorem top : P.wedge (id : Fin P.n → Fin P.n) = topGen (Ambient σ) P.n := rfl

variable [Fintype σ]

/-- The dualizing sheaf of a projective complete intersection via graded
Ext. The last dual differential from the displayed resolution defines the
coboundaries, and top degree has no outgoing differential. -/
def dualizingSheaf : (locus I).Modules :=
  extSheaf P.forms I P.ideal (∑ i, P.degrees i)

def adjunction : P.dualizingSheaf ≅
    twistingSheaf (quotientGrading I) (ds.sum - (Fintype.card σ : ℤ)) := by
  rw [← P.weight]
  exact extSheafIso P.forms I P.ideal _

end Presentation

variable [Fintype σ]

/-- Existence and independence of the complete-intersection presentation:
every such dual Koszul resolution gives the indicated twisting sheaf. -/
def DualizingTwist (I : GrIdeal σ) (ds : List ℕ) (a : ℤ) : Prop :=
  Nonempty (Presentation I ds) ∧
    ∀ P : Presentation I ds,
      Nonempty (P.dualizingSheaf ≅ twistingSheaf (quotientGrading I) a)

theorem CompleteIntersection.dualizing (h : CompleteIntersection I ds) :
    DualizingTwist I ds (ds.sum - (Fintype.card σ : ℤ)) :=
  ⟨h.presentation, fun P => ⟨P.adjunction⟩⟩

end NcCubic.Paper.CriticalCover
