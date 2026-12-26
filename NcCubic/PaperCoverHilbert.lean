/- Hilbert functions of quotients by regular sequences of prescribed degrees. -/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import StacksFrontier.Algebra.DirectSum.GradedSubmodule

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]
variable (I : Ideal (MvPolynomial σ K))

/-- Degree n in the quotient, computed as the image of polynomials of that degree. -/
def piece (n : ℕ) : Submodule K (MvPolynomial σ K ⧸ I) :=
  Submodule.quotientGrading (homogeneousSubmodule σ K) (I.restrictScalars K) n

theorem mem_piece {n : ℕ} {x : MvPolynomial σ K ⧸ I} :
    x ∈ piece I n ↔ ∃ a, IsHomogeneous a n ∧ Ideal.Quotient.mk I a = x := Iff.rfl

theorem piece_finite [Finite σ] (n : ℕ) : Module.Finite K (piece I n) := by
  let _ := Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)
  exact Module.Finite.map (homogeneousSubmodule σ K n) (I.restrictScalars K).mkQ

attribute [local instance] piece_finite

abbrev pieceDecomposition (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    DirectSum.Decomposition (piece I) :=
  Submodule.quotientGrading.decomposition _ _ (fun n _ hx => hI n hx)

def hilbert (n : ℕ) := Module.finrank K (piece I n)

def pieceProjection (a : MvPolynomial σ K) (n : ℕ) :
    piece I n →ₗ[K] piece (I ⊔ Ideal.span {a}) n :=
  (Ideal.Quotient.factorₐ K le_sup_left).toLinearMap.restrict <| by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := (mem_piece I).mp hx
    exact (mem_piece _).mpr ⟨b,hb,rfl⟩

theorem pieceProjection_surjective (a : MvPolynomial σ K) (n : ℕ) :
    Function.Surjective (pieceProjection I a n) := by
  rintro ⟨x,hx⟩
  obtain ⟨b,hb,rfl⟩ := (mem_piece _).mp hx
  exact ⟨⟨_, (mem_piece I).mpr ⟨b,hb,rfl⟩⟩, rfl⟩

def pieceMul {a : MvPolynomial σ K} {d : ℕ} (ha : a.IsHomogeneous d) (n : ℕ) :
    piece I n →ₗ[K] piece I (d + n) :=
  (LinearMap.mulLeft K (Ideal.Quotient.mk I a)).restrict <| by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := (mem_piece I).mp hx
    exact (mem_piece I).mpr ⟨a * b, ha.mul hb, map_mul _ _ _⟩

variable {I} {a : MvPolynomial σ K} {d : ℕ}

theorem pieceMul_injective (ha : a.IsHomogeneous d)
    (hreg : ∀ y, a * y ∈ I → y ∈ I) (n : ℕ) :
    Function.Injective (pieceMul I ha n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x,hx⟩ h
  obtain ⟨b,hb,rfl⟩ := (mem_piece _).mp hx
  have hm : Ideal.Quotient.mk I a * Ideal.Quotient.mk I b = 0 := congrArg Subtype.val h
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
  exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (hreg _ hm))

theorem pieceProjection_ker (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (ha : a.IsHomogeneous d) (n : ℕ) :
    LinearMap.ker (pieceProjection I a (d + n)) = LinearMap.range (pieceMul I ha n) := by
  ext ⟨x,hx⟩
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := (mem_piece _).mp hx
    have hz : Ideal.Quotient.mk (I ⊔ Ideal.span {a}) p = 0 := congrArg Subtype.val h
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hm : homogeneousComponent (d + n) (a * b) = a * homogeneousComponent n b := by
      rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
      exact DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule σ K) (j := n)
        (b := b) ((mem_homogeneousSubmodule d a).mpr ha)
    have he' := congrArg (homogeneousComponent (d + n)) he
    rw [map_add, homogeneousComponent_eq_self hp, hm] at he'
    refine ⟨⟨_,(mem_piece I).mpr ⟨_, homogeneousComponent_isHomogeneous n b, rfl⟩⟩,
      Subtype.ext ?_⟩
    change Ideal.Quotient.mk I a * Ideal.Quotient.mk I (homogeneousComponent n b) =
      Ideal.Quotient.mk I p
    rw [← he', map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
      (homogeneousComponent_mem_of_mem hI hy _), zero_add, map_mul]
  · rintro ⟨⟨y,hy⟩,he⟩
    rw [← he]
    obtain ⟨b,hb,rfl⟩ := (mem_piece I).mp hy
    apply Subtype.ext
    change Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {a})
      (Ideal.Quotient.mk I a * Ideal.Quotient.mk I b) = 0
    rw [← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

theorem pieceProjection_injective_of_lt (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (ha : a.IsHomogeneous d) {n : ℕ} (hn : n < d) :
    Function.Injective (pieceProjection I a n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x,hx⟩ h
  obtain ⟨p,hp,rfl⟩ := (mem_piece _).mp hx
  have hz : Ideal.Quotient.mk (I ⊔ Ideal.span {a}) p = 0 := congrArg Subtype.val h
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hm : homogeneousComponent n (a * b) = 0 := by
    rw [mul_comm, ← decomposition.decompose'_apply]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (homogeneousSubmodule σ K)
      ((mem_homogeneousSubmodule d a).mpr ha) hn.not_ge
  have he' := congrArg (homogeneousComponent n) he
  rw [map_add, homogeneousComponent_eq_self hp, hm, add_zero] at he'
  exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
    (he' ▸ homogeneousComponent_mem_of_mem hI hy n))

variable [Finite σ]

theorem hilbert_step (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (ha : a.IsHomogeneous d) (hreg : ∀ y, a * y ∈ I → y ∈ I) (n : ℕ) :
    hilbert (I ⊔ Ideal.span {a}) n + (if d ≤ n then hilbert I (n-d) else 0) =
      hilbert I n := by
  have h := (pieceProjection I a n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pieceProjection_surjective _ _ _), finrank_top] at h
  by_cases hn : d ≤ n
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [ite_eq_left hn, Nat.add_sub_cancel_left]
    rw [pieceProjection_ker hI ha, LinearMap.finrank_range_of_inj
      (pieceMul_injective ha hreg _)] at h
    exact h
  · rw [ite_eq_right hn]
    rw [LinearMap.ker_eq_bot.mpr
      (pieceProjection_injective_of_lt hI ha (lt_of_not_ge hn)), finrank_bot] at h
    exact h

def equivOfHilbertEq {J : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    (he : ∀ n, hilbert I n = hilbert J n) :
    (MvPolynomial σ K ⧸ I) ≃ₗ[K] MvPolynomial σ K ⧸ J := by
  let _ := pieceDecomposition I hI
  let _ := pieceDecomposition J hJ
  exact (DirectSum.decomposeLinearEquiv (piece I)).trans
    ((DirectSum.congrLinearEquiv (fun n => LinearEquiv.ofFinrankEq
      (piece I n) (piece J n) (he n))).trans (DirectSum.decomposeLinearEquiv (piece J)).symm)

end NcCubic.Paper.CriticalCover
