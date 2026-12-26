/- Geometry of the homogeneous coordinate ring at the vertex.
A radical containment can be checked on the nonzero complex points. -/
module
public import NcCubic.PolarTuple
public import NcCubic.PaperLinearActionDenominator
public import NcCubic.PaperLinearActionRigidity
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open MvPolynomial Family LinearAction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 500000

variable {N : ℕ} (F : Equation N ℂ) (hN : 3 ≤ N)
abbrev Vec (N : ℕ) := Fin N → ℂ
abbrev Tuple (N : ℕ) := Fin N → CubicPolynomial N
abbrev Q := Ideal.Quotient.mk F.coneIdeal.toIdeal

theorem domain (hN : 3 ≤ N) : IsDomain (Cone F) := by
  have hp : F.coneIdeal.toIdeal.IsPrime :=
    (Ideal.span_singleton_prime (cubic_prime F hN).ne_zero).mpr (cubic_prime F hN)
  infer_instance

theorem at_origin {d : ℕ} (hd : 0 < d) {p : CubicPolynomial N} (h : p.IsHomogeneous d) :
    eval (0 : Vec N) p = 0 := by
  have hc : p.coeff 0 = 0 := h.coeff_eq_zero (by simpa using hd.ne)
  simpa [← aeval_eq_eval,aeval_zero,constantCoeff] using hc

theorem origin_zero : eval (0 : Vec N) F.form = 0 := at_origin (by decide) F.homogeneous

def vertex : Ideal (Cone F) := RingHom.ker (evaluate F 0 (origin_zero F))

instance vertex_maximal : (vertex F).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Q F (C c), show eval (0 : Vec N) (C c) = c from eval_C _⟩)

theorem vertex_mem (p : CubicPolynomial N) : Q F p ∈ vertex F ↔ eval 0 p = 0 := Iff.rfl

abbrev Local := Localization.AtPrime (vertex F)
abbrev loc := algebraMap (Cone F) (Local F)
abbrev localForm := (loc F).comp (Q F)

theorem inj [IsDomain (Cone F)] : Function.Injective (loc F) :=
  IsLocalization.injective (Local F) (vertex F).primeCompl_le_nonZeroDivisors

theorem cone_zero (p : CubicPolynomial N) : Q F p = 0 ↔ F.form ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem cone_rel : Q F F.form = 0 := (cone_zero F _).mpr dvd_rfl

theorem radical_iff (J : Ideal (Cone F)) :
    vertex F ≤ J.radical ↔ ∀ x : Vec N, x ≠ 0 → ∀ h : eval x F.form = 0,
      ∃ a ∈ J, evaluate F x h a ≠ 0 := by
  constructor
  · intro hJ x hx hf
    obtain ⟨j,hj⟩ := exists_ne x hx
    by_contra! hn
    have hle : J ≤ RingHom.ker (evaluate F x hf) := hn
    have hv : vertex F ≤ RingHom.ker (evaluate F x hf) :=
      hJ.trans ((RingHom.ker_isPrime (evaluate F x hf)).radical_le_iff.mpr hle)
    have hh := hv ((vertex_mem F (X j)).mpr (by simp))
    change eval x (X j) = 0 at hh
    rw [eval_X] at hh
    exact hj hh
  · intro h a ha
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    have hw : p ∈ (Ideal.comap (Q F) J).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval]
      by_cases hz : x = 0
      · subst x
        exact (vertex_mem F p).mp ha
      have hf : eval x F.form = 0 := by
        rw [← aeval_eq_eval]
        apply hx
        rw [Ideal.mem_comap,cone_rel]
        exact J.zero_mem
      obtain ⟨b,hb,hne⟩ := h x hz hf
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective b
      apply (hne _).elim
      exact (congrFun (aeval_eq_eval x) z).symm.trans (hx z hb)
    obtain ⟨k,hk⟩ := hw
    refine ⟨k,?_⟩
    change Q F (p^k) ∈ J at hk
    rw [map_pow] at hk
    exact hk

end NcCubic.Paper.Polar
