/- Properness via the degree-zero piece and affine coordinates. -/
module
public import NcCubic.LiftingField
public import NcCubic.LiftingCollapse
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry
open ProjectiveCoordinateDerivatives
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem proper (n : ℕ) : IsProper (base n) := by
  let e := (Stacks.ProjectiveChart.degreeZeroEquiv ℂ n).symm
  let c : CommRingCat.of ℂ ≅ CommRingCat.of (polyGrading ℂ n 0) := e.toCommRingCatIso
  have h : base n = Proj.toSpecZero (polyGrading ℂ n) ≫ Spec.map c.hom := by
    unfold base projToSpecCoeff
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    change ((DirectSum.decompose (polyGrading ℂ n) (C r)) 0 : CubicPolynomial (n+1)) = C r
    exact DirectSum.decompose_of_mem_same _ ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _))
  have : Algebra.FiniteType (polyGrading ℂ n 0) (CubicPolynomial (n+1)) :=
    ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _,adjoin_range_X_eq_top ℂ n⟩⟩
  rw [h]
  infer_instance

theorem separated (n : ℕ) : (P n).IsSeparated := by
  have := proper n
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (base n)]
  infer_instance

abbrev aff (i : Fin (n+1)) : (P n).affineOpens :=
  ⟨coordinateOpen i, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X ℂ i) Nat.one_pos⟩

theorem union_charts : ⨆ i : Fin (n+1), coordinateOpen i = ⊤ :=
  Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top ℂ n

theorem charts_ext (I : (P n).IdealSheafData) {s t : Sec I}
    (h : ∀ i, atOpen (I.subschemeι ⁻¹ᵁ coordinateOpen i) s =
      atOpen (I.subschemeι ⁻¹ᵁ coordinateOpen i) t) : s = t := by
  refine section_ext (fun i => I.subschemeι ⁻¹ᵁ coordinateOpen i) ?_ h
  rw [← I.subschemeι.preimage_iSup,union_charts,I.subschemeι.preimage_top]

end NcCubic.Paper.Lifting
