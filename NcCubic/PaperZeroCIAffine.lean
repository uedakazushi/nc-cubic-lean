/-
The full-rank Jacobian condition over each residue field implies actual
algebraic smoothness. The inversion of a minor follows the easy implication
of Tag 00TE in StacksFrontier/RingTheory/Smooth/JacobianCriterion.lean
(Apache-2.0), which needs no dimension assumption in this direction.
-/
module

public import NcCubic.Geometry.HypersurfacePresentation
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial

variable {σ ι : Type} [Fintype ι] {K L : Type} [Field K] [Field L] [Algebra K L]

def FullRank (g : ι → MvPolynomial σ K) (φ : MvPolynomial σ K →ₐ[K] L) : Prop :=
  ∀ c : ι → L, (∀ a, ∑ i, c i * φ (pderiv a (g i)) = 0) → ∀ i, c i = 0

def AffineCondition (g : ι → MvPolynomial σ K) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] (φ : MvPolynomial σ K →ₐ[K] L),
    (∀ i, φ (g i) = 0) → FullRank g φ

theorem minor [Fintype σ] [DecidableEq ι] (g : ι → MvPolynomial σ K)
    (φ : MvPolynomial σ K →ₐ[K] L) (hi : FullRank g φ) :
    ∃ e : ι ↪ σ, (Matrix.of fun i j => φ (pderiv (e i) (g j))).det ≠ 0 := by
  let M : Matrix σ ι L := Matrix.of fun a j => φ (pderiv a (g j))
  have hli : LinearIndependent L M.transpose.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hi c
    intro a
    simpa [M,Finset.sum_apply] using congrFun hc a
  have hspan : Submodule.span L (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose,
      hli.rank_matrix, Module.finrank_pi]
  obtain ⟨e,he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_span_eq_top M hspan
  exact ⟨e,he.ne_zero⟩

theorem smoothAt_minor {S : Type} [CommRing S] [Algebra K S] [Fintype σ]
    (P : Algebra.PreSubmersivePresentation K S σ ι) (q : Ideal S) [q.IsPrime]
    (h : P.jacobian ∉ q) : Algebra.IsSmoothAt K q := by
  have : Algebra.FinitePresentation K S := P.toPresentation.finitePresentation_of_isFinite
  let d := P.jacobian
  have hu : IsUnit (algebraMap S (Localization.Away d) d) :=
    IsLocalization.map_units (Localization.Away d)
      (⟨d,Submonoid.mem_powers d⟩ : Submonoid.powers d)
  let Q := Algebra.PreSubmersivePresentation.localizationAway (Localization.Away d) d
  have hq : IsUnit (Q.comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact hu.mul hu
  have : Algebra.IsStandardSmooth K (Localization.Away d) :=
    (Algebra.SubmersivePresentation.mk _ hq).isStandardSmooth
  have hs := (Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := K) (A := S)
    (f := d)).mpr inferInstance
  exact hs (show (⟨q,‹q.IsPrime›⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.basicOpen d from h)

theorem affine_smooth [Fintype σ] (g : ι → MvPolynomial σ K) (h : AffineCondition g) :
    Algebra.Smooth K (MvPolynomial σ K ⧸ Ideal.span (Set.range g)) := by
  classical
  let I := Ideal.span (Set.range g)
  let B := MvPolynomial σ K ⧸ I
  have : Algebra.FinitePresentation K B :=
    (Algebra.Presentation.naive (v := g)).finitePresentation_of_isFinite
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr ?_),inferInstance⟩
  intro q
  let Q : Ideal B := q.asIdeal
  have : Q.IsPrime := q.isPrime
  let L := Q.ResidueField
  let φ := (IsScalarTower.toAlgHom K B L).comp (Ideal.Quotient.mkₐ K I)
  have hz (i : ι) : φ (g i) = 0 := by
    change algebraMap B L (Ideal.Quotient.mk I (g i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show g i ∈ I from Ideal.subset_span ⟨i,rfl⟩),map_zero]
  obtain ⟨e,he⟩ := minor g φ (h L φ hz)
  let P := Algebra.PreSubmersivePresentation.naive (v := g) e e.injective
  have hP : algebraMap P.Ring B = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [Algebra.Generators.algebraMap_apply, aeval_C]
      rfl
    · intro i
      rw [Algebra.Generators.algebraMap_apply, aeval_X]
      rfl
  refine smoothAt_minor P Q ?_
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hP,
    ← Ideal.algebraMap_residueField_eq_zero]
  change φ P.jacobiMatrix.det ≠ 0
  rw [AlgHom.map_det]
  have heq : φ.mapMatrix P.jacobiMatrix = Matrix.of fun i j => φ (pderiv (e i) (g j)) := by
    ext i j
    simp [P]
  rw [heq]
  exact he

end NcCubic.Paper.ResidualZero
