/- An arbitrary regular sequence in an affine polynomial ring has the
expected dimension. Apply the same argument to its nonempty projective
charts, where one appends the equation xᵢ − 1. -/
module

public import NcCubic.PaperCover
public import NcCubic.JoinProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial RingTheory.Sequence DirectSum
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R]

theorem weak_append (rs : List R) (a : R) :
    IsWeaklyRegular R (rs ++ [a]) ↔
      IsWeaklyRegular R rs ∧ IsRegular (Ideal.Quotient.mk (Ideal.ofList rs) a) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, smul_eq_mul, Ideal.mul_top]
  rw [← isSMulRegular_algebraMap_iff (R ⧸ Ideal.ofList rs), Ideal.Quotient.algebraMap_eq,
    isSMulRegular_iff_right_eq_zero_of_smul, isRegular_iff_mem_nonZeroDivisors,
    mem_nonZeroDivisors_iff_left]
  simp only [smul_eq_mul]

theorem dim_le (rs : List R) (hr : IsWeaklyRegular R rs) :
    ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length ≤ ringKrullDim R := by
  induction rs using List.reverseRecOn with
  | nil =>
    rw [Ideal.ofList_nil, ← (RingEquiv.quotientBot R).ringKrullDim]
    simp
  | append_singleton rs a ih =>
    obtain ⟨hr,ha⟩ := (weak_append rs a).mp hr
    have hle := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (isRegular_iff_mem_nonZeroDivisors.mp ha)
    have he := (DoubleQuot.quotQuotEquivQuotSup (Ideal.ofList rs)
      (Ideal.span {a})).ringKrullDim
    rw [Ideal.map_span,Set.image_singleton] at he
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_comm _ (1 : WithBot ℕ∞),
      ← add_assoc, Ideal.ofList_append, Ideal.ofList_singleton, ← he]
    exact (add_le_add_left hle _).trans (ih hr)

variable {σ : Type} [Fintype σ]

theorem dim_eq (rs : List (MvPolynomial σ ℂ)) (hr : IsWeaklyRegular (MvPolynomial σ ℂ) rs)
    (hp : Ideal.ofList rs ≠ ⊤) :
    ringKrullDim (MvPolynomial σ ℂ ⧸ Ideal.ofList rs) + rs.length = ↑(Fintype.card σ) := by
  have hk : ∀ (p : Ideal ℂ) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun _ _ => isMaximalCohenMacaulay_self_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have hS : ∀ (p : Ideal (MvPolynomial σ ℂ)) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun p _ => Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial hk p
      (Localization.AtPrime p)
  have hd : ringKrullDim (MvPolynomial σ ℂ) = (Fintype.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Semifield.toIsField ℂ), zero_add, Nat.card_eq_fintype_card]
  exact (Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular.{0,0,0}
    (k := ℂ) hS (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) _ hd rs hp
      ((dim_le rs hr).trans hd.le)).1

theorem slice_regular {V : Type} [SetLike V R] [AddSubmonoidClass V R] {𝒜 : ℕ → V} [GradedRing 𝒜] {x : R} (hx : x ∈ 𝒜 1) :
    IsRegular (x - 1) := by
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_left]
  intro y hy
  rw [sub_mul,one_mul,sub_eq_zero] at hy
  apply (decompose 𝒜).injective
  rw [decompose_zero]
  ext n
  change ((decompose 𝒜 y n : 𝒜 n) : R) = 0
  induction n with
  | zero =>
    conv_lhs => rw [← hy]
    exact coe_decompose_mul_of_left_mem_of_not_le 𝒜 hx (by decide)
  | succ n ih =>
    conv_lhs => rw [← hy, Nat.add_comm]
    rw [coe_decompose_mul_add_of_left_mem 𝒜 hx,ih,mul_zero]

end NcCubic.Paper.ResidualZero
