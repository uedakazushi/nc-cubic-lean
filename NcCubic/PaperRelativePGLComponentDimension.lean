/- Actual Krull dimensions of the irreducible components on the
projective incidence scheme. The relative dimension obtained from
the PGL atlas agrees with the weighted presentation. -/
module
public import NcCubic.PaperRelativePGLAtlas
public import NcCubic.PaperRelativePGLFrameDimension
public import Mathlib.Data.ENat.Monoid

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative FermatDimensions
variable {N : ℕ} [NeZero N] (hN : 0 < N)

def projectiveDimension (N k : ℕ) : ℕ := pairDimension N k - 1

theorem component_pullback_dimension (h : 3 ≤ N) (i : Index N) :
    topologicalKrullDim ((pairMap hN).left ⁻¹' (components hN h i).val) =
      (pairDimension N (count i) : WithBot ℕ∞) := by
  let C := (components hN h i).val
  let e : (frameProjection hN ⁻¹' C) ≃ₜ ((pairMap hN).left ⁻¹' C) :=
    (space hN).symm.subtype (fun _ => Iff.rfl)
  exact e.isHomeomorph.topologicalKrullDim_eq.symm.trans
    ((frame_atlas hN).dimension_preimage h i)

omit [NeZero N] in
theorem pair_positive (h : 3 ≤ N) (i : Index N) : 1 ≤ pairDimension N (count i) := by
  have h₁ := count_pos i
  have h₂ : 1 ≤ 3*N - 8 := by omega
  exact (Nat.mul_le_mul h₁ h₂).trans (Nat.le_add_right _ _)

theorem component_dimension (h : 3 ≤ N) (i : Index N) :
    topologicalKrullDim (components hN h i).val =
      (projectiveDimension N (count i) : WithBot ℕ∞) := by
  have := (pairs_finite hN).1
  have e := (pairFraming hN).closed_dimension (pairCoordinates hN)
    (isClosed_of_mem_irreducibleComponents _ (components hN h i).property)
    (components hN h i).property.1
  apply ENat.WithBot.add_one_cancel.mp
  rw [← e,component_pullback_dimension,projectiveDimension,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (pair_positive h i)]

omit [NeZero N] in
theorem dimension_formula (h : 3 ≤ N) (i : Index N) :
    (projectiveDimension N (count i) : ℤ) - ((N^2 - 1 : ℕ) : ℤ) =
      relativeDim N (count i) := by
  have h₁ := pair_positive h i
  have h₂ : 1 ≤ N^2 := Nat.one_le_pow _ _ (by omega)
  rw [← pairDimension_formula h (count_le i),projectiveDimension,Nat.cast_sub h₁,
    Nat.cast_sub h₂,Nat.cast_pow]
  ring

end NcCubic.Paper.RelativePGL
