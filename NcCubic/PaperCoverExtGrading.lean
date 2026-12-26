/- Grading of the last dual cochains and the cohomology of the dual resolution.
In degree i, the top Koszul generator of weight w must be sent to S(-N)_{w+i}. -/
module

public import NcCubic.PaperCoverExt
public import NcCubic.PaperCoverSheaf
public import NcCubic.PaperCoverDegree

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover.Adjunction
open MvPolynomial AlgebraicGeometry Koszul CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistGrading integerGrading twistingSheaf
  associatedModuleSheaf)
open Stacks.HomogeneousIdeal (quotientGrading)
open Stacks.GradedLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Ambient (σ : Type) := MvPolynomial σ ℂ

variable {σ : Type} [Fintype σ] {n : ℕ} (f : Fin n → Ambient σ) (I : GrIdeal σ)
    (he : Ideal.span (Set.range f) = I.toIdeal) (w : ℕ)

/-- In degree i of the dual complex with values in S(-N), evaluate on the
basis vector of the top exterior power, whose degree is w. -/
def dualGrade (σ : Type) [Fintype σ] (n w : ℕ) (i : ℤ) :
    Submodule ℤ (DualTop (Ambient σ) n) :=
  ((twistGrading (S := Ambient σ) (homogeneousSubmodule σ ℂ) (-(Fintype.card σ : ℤ))) (w+i)).comap
    (value (Ambient σ) n).toAddMonoidHom.toIntLinearMap

/-- The grading inherited by the top cohomology from the top cochains. -/
def extGrade (i : ℤ) : Submodule ℤ (TopExt f) :=
  (dualGrade σ n w i).map (boundaries f).mkQ.toAddMonoidHom.toIntLinearMap

theorem mem_extGrade (i : ℤ) (x : TopExt f) :
    x ∈ extGrade f w i ↔
    coeffEquiv f I.toIdeal he x ∈
      twistGrading (S := Ambient σ ⧸ I.toIdeal) (quotientGrading I)
        (w - (Fintype.card σ : ℤ)) i := by
  change (∃ φ : DualTop (Ambient σ) n,
    value (Ambient σ) n φ ∈ integerGrading (S := Ambient σ) (homogeneousSubmodule σ ℂ)
      (w + i + -(Fintype.card σ : ℤ)) ∧ Submodule.Quotient.mk φ = x) ↔
    coeffEquiv f I.toIdeal he x ∈ integerGrading (S := Ambient σ ⧸ I.toIdeal)
      (quotientGrading I) (i + (w - (Fintype.card σ : ℤ)))
  rw [show (w : ℤ) + i + -(Fintype.card σ : ℤ) = i + (w - (Fintype.card σ : ℤ)) by omega]
  unfold integerGrading
  split
  · constructor
    · rintro ⟨φ,hφ,rfl⟩
      rw [coeffEquiv_mk]
      exact ⟨_,hφ,rfl⟩
    · rintro ⟨g,hg,h⟩
      obtain ⟨φ,rfl⟩ := value_surjective (Ambient σ) n g
      refine ⟨φ,hg,(coeffEquiv f I.toIdeal he).injective ?_⟩
      rw [coeffEquiv_mk]
      exact h
  · simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨φ,hφ,rfl⟩
      rw [coeffEquiv_mk]
      exact (congrArg (Ideal.Quotient.mk I.toIdeal) hφ).trans (map_zero _)
    · intro h
      have hx := (coeffEquiv f I.toIdeal he).injective
        (h.trans (map_zero (coeffEquiv f I.toIdeal he)).symm)
      exact ⟨0,map_zero _,hx.symm⟩

@[instance_reducible] def extDecomposition : DirectSum.Decomposition (extGrade f w) :=
  (internal_of_equiv (extGrade f w) _ (coeffEquiv f I.toIdeal he)
    (mem_extGrade f I he w)).chooseDecomposition

theorem extGradedSMul :
    let _ := quotientAction f I.toIdeal he
    SetLike.GradedSMul (quotientGrading I) (extGrade f w) := by
  let _ := quotientAction f I.toIdeal he
  exact gradedSMul_of_equiv _ _ _ (coeffEquivOver f I.toIdeal he) (mem_extGrade f I he w)

def extSheaf : (locus I).Modules :=
  let _ := quotientAction f I.toIdeal he
  let _ := extDecomposition f I he w
  let _ := extGradedSMul f I he w
  associatedModuleSheaf (quotientGrading I) (extGrade f w)

def extSheafIso : extSheaf f I he w ≅
    twistingSheaf (quotientGrading I) (w - (Fintype.card σ : ℤ)) := by
  let _ := quotientAction f I.toIdeal he
  let _ := extDecomposition f I he w
  let _ := extGradedSMul f I he w
  exact sheafIsoOfGradedEquiv _ _ _ (coeffEquivOver f I.toIdeal he) (mem_extGrade f I he w)

end NcCubic.Paper.CriticalCover.Adjunction
