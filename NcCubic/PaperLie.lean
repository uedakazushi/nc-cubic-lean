/- A-v66, Lemma pg-basepoint-free-lie. -/
module

public import NcCubic.SemisimpleFactors
public import NcCubic.RadicalElimination
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace NcCubic.Paper
open LieAlgebra LieAlgebra.SpecialLinear Module
open scoped DirectSum

namespace LieFactors

/-- The usual trace-zero two-by-two matrices. -/
abbrev slTwo := sl (Fin 2) ℂ

theorem dim_slTwo : finrank ℂ slTwo = 3 := by
  let tr := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  have htop : tr.range = ⊤ := LinearMap.range_eq_top.mpr Matrix.trace_surjective
  have heq := tr.finrank_range_add_finrank_ker
  rw [htop, finrank_top, finrank_self, finrank_matrix, Fintype.card_fin, finrank_self] at heq
  change finrank ℂ tr.ker = 3
  omega

theorem diag_eq_neg (X : slTwo) : X.val 1 1 = - X.val 0 0 := by
  have h : Matrix.trace X.val = 0 := X.property
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
  exact eq_neg_of_add_eq_zero_right h

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {h e f : L}

theorem reversed_brackets (t : IsSl2Triple h e f) :
    ⁅e, h⁆ = -((2 : ℂ) • e) ∧ ⁅f, h⁆ = (2 : ℂ) • f ∧ ⁅f, e⁆ = -h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← lie_skew, t.lie_h_e_smul ℂ]
  · rw [← lie_skew, t.lie_lie_smul_f ℂ, neg_neg]
  · rw [← lie_skew, t.lie_e_f]

/-- Send the diagonal, upper, and lower matrix entries to the chosen triple. -/
def tripleHom (t : IsSl2Triple h e f) : slTwo →ₗ⁅ℂ⁆ L where
  toFun X := X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f
  map_add' := by
    intro X Y
    change (X.val + Y.val) 0 0 • h + (X.val + Y.val) 0 1 • e +
      (X.val + Y.val) 1 0 • f = _
    simp only [Matrix.add_apply]
    module
  map_smul' := by
    intro c X
    change (c • X.val) 0 0 • h + (c • X.val) 0 1 • e + (c • X.val) 1 0 • f =
      c • (X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f)
    simp only [Matrix.smul_apply, smul_eq_mul]
    module
  map_lie' := by
    intro X Y
    obtain ⟨heh, hfh, hfe⟩ := reversed_brackets t
    simp only [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      diag_eq_neg, add_lie, lie_add, smul_lie, lie_smul, lie_self, t.lie_e_f,
      t.lie_h_e_smul ℂ, t.lie_lie_smul_f ℂ, heh, hfh, hfe]
    module

theorem tripleHom_injective (t : IsSl2Triple h e f) : Function.Injective (tripleHom t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  change X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f = 0 at hX
  obtain ⟨heh, hfh, hfe⟩ := reversed_brackets t
  have hc : X.val 1 0 = 0 := by
    have h' := congrArg (fun v => ⁅e, ⁅e, v⁆⁆) hX
    simpa [lie_add, lie_smul, lie_neg, heh, t.lie_e_f, smul_eq_zero, t.e_ne_zero] using h'
  have hb : X.val 0 1 = 0 := by
    have h' := congrArg (fun v => ⁅f, ⁅f, v⁆⁆) hX
    simpa [lie_add, lie_smul, lie_neg, hfh, hfe, smul_eq_zero, t.f_ne_zero] using h'
  have ha : X.val 0 0 = 0 := by simpa [hb, hc, smul_eq_zero, t.h_ne_zero] using hX
  apply Subtype.ext
  change X.val = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag_eq_neg, ha, hb, hc]

variable [FiniteDimensional ℂ L]

/-- In each simple factor the rank-one root supplies a triple. Its injective
homomorphism from the matrix algebra is onto by the dimension calculation. -/
theorem simple_equiv_slTwo [IsSimple ℂ L]
    (forms : Set (LinearMap.BilinForm ℂ L))
    (hcomp : ∀ H ∈ forms, LieObstruction.Compatible H)
    (hfree : LieObstruction.BasepointFree forms) :
    Nonempty (L ≃ₗ⁅ℂ⁆ slTwo) := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ L
  let H := LieSubalgebra.engel ℂ x
  let : H.IsCartanSubalgebra := hx
  have hdim := RootWitness.cartan_finrank_eq_one_of_compatible (H := H) forms hcomp hfree
  obtain ⟨α⟩ := RankOneDimension.root_nonempty H hdim
  obtain ⟨h, e, f, t, _, _⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero
    (H.isNonZero_coe_root α)
  have hdim' : finrank ℂ slTwo = finrank ℂ L :=
    dim_slTwo.trans (RankOneDimension.finrank_eq_three_of_rank_one H hdim).symm
  have hi := tripleHom_injective t
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tripleHom t).toLinearMap) hdim').mp hi
  exact ⟨(LieEquiv.ofBijective (tripleHom t) ⟨hi, hs⟩).symm⟩

/-- Componentwise isomorphisms of ideals give a Lie isomorphism of the
external direct sums. -/
def sumEquiv {k : ℕ} (I : Fin k → LieIdeal ℂ L)
    (u : ∀ i, I i ≃ₗ⁅ℂ⁆ slTwo) :
    (⨁ i, ↥(I i)) ≃ₗ⁅ℂ⁆ (⨁ _ : Fin k, slTwo) :=
  { DirectSum.congrLinearEquiv (fun i => (u i).toLinearEquiv) with
    map_lie' := by
      intro x y
      apply DirectSum.ext
      intro i
      change u i (⁅x, y⁆ i) = _
      rw [DirectSum.bracket_apply, DirectSum.bracket_apply]
      exact (u i).map_lie (x i) (y i) }

/-- The sum of the inclusions is a Lie isomorphism precisely because
distinct ideals commute and the underlying submodules form an internal sum. -/
def assemble {k : ℕ} (I : Fin k → LieIdeal ℂ L)
    (hc : Pairwise fun i j => ∀ (x : I i) (y : I j), ⁅(x : L), (y : L)⁆ = 0)
    (hs : DirectSum.IsInternal fun i => (I i).toSubmodule) :
    (⨁ i, ↥(I i)) ≃ₗ⁅ℂ⁆ L :=
  LieEquiv.ofBijective (DirectSum.toLieAlgebra L (fun i => (I i).incl) hc) hs

theorem semisimple_equiv [IsSemisimple ℂ L]
    (forms : Set (LinearMap.BilinForm ℂ L))
    (hcomp : ∀ H ∈ forms, LieObstruction.Compatible H)
    (hfree : LieObstruction.BasepointFree forms) :
    ∃ k : ℕ, Nonempty (L ≃ₗ⁅ℂ⁆ (⨁ _ : Fin k, slTwo)) := by
  classical
  let ι := SemisimpleFactors.Index ℂ L
  let : Fintype ι := Fintype.ofFinite ι
  let k := Fintype.card ι
  let a : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let I : Fin k → LieIdeal ℂ L := fun i => (a i).val
  have hi : iSupIndep (fun i => (I i).toSubmodule) :=
    SemisimpleFactors.subspaces_independent.comp a.injective
  have ht : (⨆ i, (I i).toSubmodule) = ⊤ :=
    (a.surjective.iSup_comp (fun j => j.val.toSubmodule)).trans
      SemisimpleFactors.subspaces_sup_eq_top
  have hs := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  have hc : Pairwise fun i j => ∀ (x : I i) (y : I j), ⁅(x : L), (y : L)⁆ = 0 :=
    fun i j hij => SemisimpleFactors.ideals_commute _ _ (a.injective.ne hij)
  have hu : ∀ i, Nonempty (I i ≃ₗ⁅ℂ⁆ slTwo) := by
    intro i
    let : IsSimple ℂ (I i) := IsSemisimple.isSimple_of_isAtom _ (a i).property
    exact simple_equiv_slTwo (LieObstruction.restrictedForms (I i).incl forms)
      (LieObstruction.restrictedForms_compatible (I i).incl forms hcomp)
      (LieObstruction.restrictedForms_basepointFree (I i).incl (I i).incl_injective forms hfree)
  exact ⟨k, ⟨(assemble I hc hs).symm.trans (sumEquiv I fun i => (hu i).some)⟩⟩

end LieFactors

/-- A centerless perfect algebra with a basepoint-free system satisfying
the four-variable identity is a direct sum of trace-zero matrix Lie algebras.
There are no factors exactly when the original Lie algebra is zero. -/
def LieStatement : Prop :=
  ∀ (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L],
    derivedSeries ℂ L 1 = ⊤ → center ℂ L = ⊥ →
    ∀ (forms : Submodule ℂ (LinearMap.BilinForm ℂ L)),
      (∀ H ∈ forms, H.IsSymm) →
      (∀ H ∈ forms, ∀ a b c d : L,
        H ⁅a, b⁆ ⁅c, d⁆ + H ⁅b, c⁆ ⁅a, d⁆ + H ⁅c, a⁆ ⁅b, d⁆ = 0) →
      (∀ v : L, v ≠ 0 → ∃ H ∈ forms, H v v ≠ 0) →
      ∃ k : ℕ, Nonempty (L ≃ₗ⁅ℂ⁆ (⨁ _ : Fin k, ↥(sl (Fin 2) ℂ))) ∧
        (Subsingleton L ↔ k = 0)

theorem lie : LieStatement := by
  intro L _ _ _ hp hc forms _hsym hcomp hfree
  let : HasTrivialRadical ℂ L :=
    ⟨LieObstruction.radical_eq_bot_of_compatible_basepointFree hp hc forms hcomp hfree⟩
  obtain ⟨k, ⟨e⟩⟩ := LieFactors.semisimple_equiv (L := L) forms hcomp hfree
  refine ⟨k, ⟨e⟩, ?_⟩
  have hdim := e.toLinearEquiv.finrank_eq
  rw [finrank_directSum] at hdim
  simp only [LieFactors.dim_slTwo, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hdim
  rw [← Module.finrank_zero_iff (R := ℂ), hdim]
  simp

end NcCubic.Paper
