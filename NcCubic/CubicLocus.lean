module

public import NcCubic.GradientRadical
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension

@[expose] public noncomputable section
namespace NcCubic.CubicLocus
open MvPolynomial
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} [Fintype σ]
variable {F G H : MvPolynomial σ ℂ}

/-- A proper ideal containing a system with isolated zero at the origin
needs at least as many generators as there are coordinates. -/
theorem card_le_of_isolated {ι : Type} (g : ι → MvPolynomial σ ℂ)
    {d : ℕ} (hd : d ≠ 0) (hg : ∀ i, (g i).IsHomogeneous d)
    (hiso : ∀ x, (∀ i, eval x (g i) = 0) → x = 0)
    (S : Finset (MvPolynomial σ ℂ)) (hS : Ideal.span (S : Set (MvPolynomial σ ℂ)) ≠ ⊤)
    (hle : Ideal.span (Set.range g) ≤ Ideal.span (S : Set (MvPolynomial σ ℂ))) :
    Fintype.card σ ≤ S.card := by
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes hS
  have := hp.1.1
  have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp
  rw [GradientSyzygy.prime_eq_origin_of_span_le g hd hg hiso p (hle.trans hp.1.2),
    Stacks.MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card] at h
  exact_mod_cast h

/-- A factorization of a smooth cubic in ≥3 variables has comaximal factors.
The estimate uses the two generators, without assuming them homogeneous. -/
theorem comaximal_of_factorization (hN : 3 ≤ Fintype.card σ)
    (hF : F.IsHomogeneous 3)
    (hiso : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0)
    (h : F = G * H) : Ideal.span {G, H} = ⊤ := by
  by_contra hp
  let S : Finset (MvPolynomial σ ℂ) := {G, H}
  have hS : (S : Set (MvPolynomial σ ℂ)) = {G,H} := by simp [S]
  have hh := card_le_of_isolated (fun i => pderiv i F) (by decide : 2 ≠ 0)
    (fun i => by simpa using hF.pderiv (i := i)) hiso S (by rwa [hS]) (by
      rw [hS, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change pderiv i F ∈ Ideal.span {G,H}
      rw [h, pderiv_mul]
      exact Ideal.mem_span_pair.mpr ⟨pderiv i H, pderiv i G, by ring⟩)
  have h2 : S.card ≤ 2 := by simpa using Finset.card_insert_le G ({H} : Finset _)
  omega

omit [Fintype σ] in
/-- Connectedness of a cone, in the form needed here. If two factors are
comaximal, each nonunit factor has zero constant term. Take the homogeneous
core of a maximal ideal containing the factor and use primality of that core. -/
theorem factor_eval_zero (hF : F.IsHomogeneous 3) (h : F = G * H)
    (hc : Ideal.span {G,H} = ⊤) (hG : ¬ IsUnit G) : eval 0 G = 0 := by
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (Ideal.span {G})
    (fun ht => hG (Ideal.span_singleton_eq_top.mp ht))
  have hg := (Ideal.span_singleton_le_iff_mem M).mp hle
  let P := M.homogeneousCore (homogeneousSubmodule σ ℂ)
  have hp : P.toIdeal.IsPrime := hM.isPrime.homogeneousCore
  have hf : F ∈ P.toIdeal := Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    (𝒜 := homogeneousSubmodule σ ℂ) (I := M) ⟨3, hF⟩
    (by rw [h]; exact Ideal.mul_mem_right _ _ hg)
  rw [h] at hf
  have hgp : G ∈ P.toIdeal := (hp.mem_or_mem hf).resolve_right fun hh => by
    have hm : H ∈ M := Ideal.toIdeal_homogeneousCore_le _ M hh
    apply hM.ne_top
    exact top_unique (hc ▸ (show Ideal.span {G,H} ≤ M from
      Ideal.span_le.mpr (by rintro _ (rfl | rfl); exact hg; exact hm)))
  have h0 := homogeneousComponent_mem_of_mem P.isHomogeneous hgp 0
  rw [homogeneousComponent_zero] at h0
  rw [eval_zero, constantCoeff_eq]
  by_contra hz
  exact hp.ne_top (P.toIdeal.eq_top_of_isUnit_mem h0 ((isUnit_iff_ne_zero.mpr hz).map C))

theorem prime_cubic (hN : 3 ≤ Fintype.card σ)
    (hF : F.IsHomogeneous 3)
    (hiso : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) : Prime F := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    have he : eval 0 F = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hF.coeff_eq_zero (by simp)
    exact (hu.map (eval 0)).ne_zero he
  intro G H h
  have hc := comaximal_of_factorization hN hF hiso h
  by_contra! hu
  have hg := factor_eval_zero hF h hc hu.1
  have hh := factor_eval_zero hF (h.trans (mul_comm G H)) (Ideal.span_pair_comm.trans hc) hu.2
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (show (1 : MvPolynomial σ ℂ) ∈ Ideal.span {G,H}
    by rw [hc]; exact Submodule.mem_top)
  have := congrArg (eval 0) hab
  simp only [map_add, map_mul, hg, hh, mul_zero, add_zero, map_one] at this
  exact zero_ne_one this

/-- An explicit nonempty homogeneous principal open of the punctured cone,
dense in V(F). The last clause tests density against *every* polynomial.
For F = 0 this is the entire ambient space, and divisibility means equality
to zero. This formulation also records density in the projectivization. -/
def Generically (F : MvPolynomial σ ℂ) (p : (σ → ℂ) → Prop) : Prop :=
  ∃ (d : ℕ) (D : MvPolynomial σ ℂ), D.IsHomogeneous d ∧
    (∃ x, eval x F = 0 ∧ eval x D ≠ 0) ∧
    (∀ x, eval x F = 0 → eval x D ≠ 0 → x ≠ 0 ∧ p x) ∧
    ∀ Q, (∀ x, eval x F = 0 → eval x D ≠ 0 → eval x Q = 0) → F ∣ Q

omit [Fintype σ] in
theorem Generically.mono {p q : (σ → ℂ) → Prop} (h : Generically F p)
    (imp : ∀ x, eval x F = 0 → x ≠ 0 → p x → q x) : Generically F q := by
  obtain ⟨d,D,hD,hex,hp,hd⟩ := h
  refine ⟨d,D,hD,hex,?_,hd⟩
  intro x hx hdx
  obtain ⟨h0,hh⟩ := hp x hx hdx
  exact ⟨h0,imp x hx h0 hh⟩

theorem dvd_of_vanish_on_cone (hprime : (Ideal.span {F}).IsPrime)
    (h : ∀ x, eval x F = 0 → eval x G = 0) : F ∣ G := by
  rw [← Ideal.mem_span_singleton, ← hprime.radical,
    ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff, zeroLocus_span]
  simpa [aeval_eq_eval] using h

theorem generic_of_homogeneous {p : (σ → ℂ) → Prop} {d : ℕ}
    (hprime : (Ideal.span {F}).IsPrime) (hG : G.IsHomogeneous d) (hnd : ¬ F ∣ G)
    (hp : ∀ x, eval x F = 0 → eval x G ≠ 0 → x ≠ 0 ∧ p x) : Generically F p := by
  refine ⟨d,G,hG,?_,hp,?_⟩
  · by_contra! h
    exact hnd (dvd_of_vanish_on_cone hprime h)
  intro Q hQ
  have hdiv : F ∣ G * Q := dvd_of_vanish_on_cone hprime fun x hx => by
    rw [map_mul]
    by_cases hz : eval x G = 0
    · rw [hz, zero_mul]
    · rw [hQ x hx hz, mul_zero]
  simp only [← Ideal.mem_span_singleton] at hdiv hnd ⊢
  exact (hprime.mem_or_mem hdiv).resolve_left hnd

/-- A single homogeneous open works simultaneously on the ambient space
and on the irreducible hypersurface whenever it meets the latter. -/
theorem generic_both {p : (σ → ℂ) → Prop} {d : ℕ} (hprime : Prime F)
    (hG : G.IsHomogeneous d) (hnd : ¬ F ∣ G)
    (hp : ∀ x, eval x G ≠ 0 → x ≠ 0 ∧ p x) :
    Generically 0 p ∧ Generically F p := by
  refine ⟨generic_of_homogeneous ?_ hG ?_ (fun x _ => hp x),
    generic_of_homogeneous ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime)
      hG hnd (fun x _ => hp x)⟩
  · rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  · exact fun h => hnd ((zero_dvd_iff.mp h).symm ▸ dvd_zero F)

end NcCubic.CubicLocus
