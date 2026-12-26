/- A smooth projective complete intersection and the homogeneous
maximal ideal of its coordinate ring. The list may contain linear
equations and may be empty. -/
module

public import NcCubic.PaperVanishingDepth
public import NcCubic.PaperZeroCI
public import StacksFrontier.RingTheory.MvPolynomial.VariablesRegular

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open MvPolynomial AlgebraicGeometry CategoryTheory
open CriticalCover (CompleteIntersection Presentation GrIdeal locus)
open ResidualZero (structureMap)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Idx (r : ℕ) := Fin (r+1)
abbrev S (r : ℕ) := MvPolynomial (Idx r) ℂ
abbrev Vec (r : ℕ) := Idx r → ℂ
abbrev origin (r : ℕ) : Ideal (S r) := Ideal.span (Set.range X)

structure Variety (r n : ℕ) where
  ideal : GrIdeal (Idx r)
  degrees : List ℕ
  ci : CompleteIntersection ideal degrees
  dimension : degrees.length + n = r
  smooth : Smooth (structureMap ideal)

namespace Variety
variable {r n : ℕ} (Z : Variety r n)

abbrev presentation : Presentation Z.ideal Z.degrees := Classical.choice Z.ci.presentation
abbrev Index := Fin Z.presentation.n
abbrev F := Z.presentation.forms
abbrev d := Z.presentation.degrees
abbrev scheme := locus Z.ideal
abbrev proj := structureMap Z.ideal

theorem dimensions : Z.presentation.n + n = r := by
  rw [Presentation.length,Z.dimension]

theorem in_origin : Z.ideal.toIdeal ≤ origin r := by
  rw [← Z.presentation.ideal,Ideal.span_le,Set.range_subset_iff]
  intro j
  exact Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule
    (Z.presentation.homogeneous j).1 (Z.presentation.homogeneous j).2

theorem ci_depth : (↑(n+1) : ℕ∞) ≤ Module.depth (S r) (origin r) (S r ⧸ Z.ideal.toIdeal) := by
  have hv : (↑(r+1) : ℕ∞) ≤ Module.depth (S r) (origin r) (S r) := by
    have h := Stacks.Depth.ModNonzerodivisor.length_le_depth_of_isWeaklyRegular (origin r)
      (rs := List.ofFn MvPolynomial.X) (fun _ h => Ideal.subset_span (List.mem_ofFn.mp h))
      (MvPolynomial.isWeaklyRegular_ofFn_X (R := ℂ) r)
    simpa using h
  have hd := depth_quot (origin r) (List.ofFn Z.F) (fun x hx => Z.in_origin (by
      rw [← Z.presentation.ideal]
      exact Ideal.subset_span (by simpa [F] using hx)))
    Z.presentation.regular.toIsWeaklyRegular
  rw [Ideal.ofList_ofFn,smul_eq_mul,Ideal.mul_top,show Z.F = Z.presentation.forms from rfl,
    Z.presentation.ideal,List.length_ofFn] at hd
  apply (ENat.add_le_add_iff_right (k := (Z.presentation.n : ℕ∞)) (by simp)).mp
  rw [hd,← Nat.cast_add,show n+1+Z.presentation.n = r+1 by have := Z.dimensions; omega]
  exact hv

/-- Nonzero complex points on the affine cone. -/
def Point := {x : Vec r // x ≠ 0 ∧ ∀ i, eval x (Z.F i) = 0}

variable {Z} (x : Z.Point)

abbrev Point.coord : Vec r := x.val
theorem Point.ne : x.coord ≠ 0 := x.property.1
theorem Point.zero (i : Z.Index) : eval x.coord (Z.F i) = 0 := x.property.2 i

theorem Point.vanish : Z.ideal.toIdeal ≤ RingHom.ker (eval x.coord) := by
  rw [← Z.presentation.ideal,Ideal.span_le,Set.range_subset_iff]
  exact x.zero

end Variety
end NcCubic.Paper.LowTwist
