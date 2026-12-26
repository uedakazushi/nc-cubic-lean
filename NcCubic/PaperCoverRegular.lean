/-
Copyright (c) 2026 nc-cubic contributors. All rights reserved.
The local CM calculation follows NcCubic.GradientRegularity, which uses the
pinned StacksFrontier/RingTheory/CompleteIntersection/RingMap/Criteria.lean
(Apache-2.0). Here the polynomial index type and equation degrees may vary.
-/
module

public import NcCubic.PaperGradient

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K] [Fintype σ] [IsAlgClosed K]

/-- Homogeneous equations that cut out just the origin, allowing distinct
positive degrees (quadratic partials followed by linear parameters). -/
def IsParameterList (rs : List (MvPolynomial σ K)) : Prop :=
  rs.length = Fintype.card σ ∧
  (∀ f ∈ rs, ∃ d > 0, f.IsHomogeneous d) ∧
  ∀ x : σ → K, (∀ f ∈ rs, eval x f = 0) → x = 0

variable {rs : List (MvPolynomial σ K)}

omit [IsAlgClosed K] in
theorem IsParameterList.zeroLocus (h : IsParameterList rs) :
    MvPolynomial.zeroLocus K (Ideal.ofList rs) = {0} := by
  rw [Ideal.ofList, zeroLocus_span]
  ext x
  constructor
  · intro hx
    exact h.2.2 x (fun f hf => hx f hf)
  · intro hx f hf
    rw [Set.mem_singleton_iff] at hx
    subst x
    obtain ⟨d,hd,hf'⟩ := h.2.1 f hf
    have hc : f.coeff 0 = 0 := hf'.coeff_eq_zero (by simpa using hd.ne)
    simpa [aeval_zero, constantCoeff] using hc

theorem IsParameterList.radical (h : IsParameterList rs) :
    (Ideal.ofList rs).radical = vanishingIdeal K ({0} : Set (σ → K)) := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), h.zeroLocus]

theorem IsParameterList.proper (h : IsParameterList rs) : Ideal.ofList rs ≠ ⊤ := by
  intro he
  have hmax : (Ideal.ofList rs).radical.IsMaximal := by rw [h.radical]; infer_instance
  exact hmax.ne_top (Ideal.radical_eq_top.mpr he)

theorem IsParameterList.dimension (h : IsParameterList rs) :
    ringKrullDim (MvPolynomial σ K ⧸ Ideal.ofList rs) = 0 := by
  let _ : Nontrivial (MvPolynomial σ K ⧸ Ideal.ofList rs) :=
    Ideal.Quotient.nontrivial_iff.mpr h.proper
  apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
  apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
  intro P hP
  have hmax : (Ideal.ofList rs).radical.IsMaximal := by rw [h.radical]; infer_instance
  have hle : (Ideal.ofList rs).radical ≤ P := by
    simpa only [hP.1.1.radical] using Ideal.radical_mono hP.1.2
  exact (hmax.eq_of_le hP.1.1.ne_top hle) ▸ hmax

theorem IsParameterList.regular (h : IsParameterList rs) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ K) rs := by
  let m := vanishingIdeal K ({0} : Set (σ → K))
  have hm : Ideal.ofList rs ≤ m := by
    rw [show m = _ from h.radical.symm]
    exact Ideal.le_radical
  have hk : ∀ (p : Ideal K) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun _ _ => isMaximalCohenMacaulay_self_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have hS : ∀ (p : Ideal (MvPolynomial σ K)) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun p _ => Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial hk p
      (Localization.AtPrime p)
  have hd : ringKrullDim (MvPolynomial σ K) = (Fintype.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Semifield.toIsField K), zero_add, Nat.card_eq_fintype_card]
  have hreg := (Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular
    (k := K) hS (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) _ hd rs h.proper
    (by rw [h.dimension, zero_add, h.1])).2 m hm (Localization.AtPrime m)
  refine ⟨HomogeneousSequence.weaklyRegular_of_localized _ ?_ hreg.toIsWeaklyRegular, ?_⟩
  · intro r hr
    obtain ⟨d,_,hd⟩ := h.2.1 r hr
    exact ⟨d,hd⟩
  · rw [smul_eq_mul, Ideal.mul_top]
    exact Ne.symm h.proper

theorem regular_prefix {R : Type*} [CommRing R] {s t : List R}
    (h : RingTheory.Sequence.IsRegular R (s ++ t)) :
    RingTheory.Sequence.IsRegular R s := by
  refine ⟨((isWeaklyRegular_append_iff _ _ _).mp h.toIsWeaklyRegular).1, ?_⟩
  have hp := h.top_ne_smul
  rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList_append] at hp
  rw [smul_eq_mul, Ideal.mul_top]
  exact Ne.symm (ne_top_of_le_ne_top (Ne.symm hp) le_sup_left)

theorem regular_step {R : Type*} [CommRing R] {s t : List R} {a : R}
    (h : IsWeaklyRegular R (s ++ a :: t)) (y : R)
    (hy : a * y ∈ Ideal.ofList s) : y ∈ Ideal.ofList s := by
  have hh := (isWeaklyRegular_iff_forall_mul_mem _).mp h s.length (by simp) y
  simp only [List.take_left, List.getElem_append_right (le_refl s.length),
    Nat.sub_self, List.getElem_cons_zero] at hh
  exact hh hy

end NcCubic.Paper.CriticalCover
