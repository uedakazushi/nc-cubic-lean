/- Connectedness of the punctured local spectrum, Stacks Tag 0BLR.
The zero-locus reduction follows the pinned StacksFrontier proof in
RingTheory/Branches/Completion/PuncturedSpectrum.lean (Apache-2.0).
For the algebraic step we cancel the two powers in the module directly
and use the local unit criterion, without passing to the completion. -/
module

public import NcCubic.PaperZeroCIHartogs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace NcCubic.Paper.ResidualZero.Hartogs
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R]

/-- Two annihilating ideals cannot meet only at the closed point if
the local ring has depth at least two. -/
theorem no_separation [IsNoetherianRing R] (hd : (2 : ℕ∞) ≤ Module.depth R (maximalIdeal R) R)
    {I J : Ideal R} (hz : I*J = ⊥) (hr : maximalIdeal R ≤ (I ⊔ J).radical) :
    I = ⊥ ∨ J = ⊥ := by
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := regular_pair hd
  obtain ⟨m,hm⟩ := hr hx
  obtain ⟨n,hn⟩ := hr hy
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c,hc,d,hd,he'⟩ := Submodule.mem_sup.mp hn
  have zero {z w : R} (h : z ∈ I) (h' : w ∈ J) : z*w = 0 := by
    simpa [hz] using Ideal.mul_mem_mul h h'
  have eq : y^n • a = x^m • c := by
    simp only [smul_eq_mul]
    linear_combination -a * he' + c * he + zero ha hd - zero hc hb
  obtain ⟨e,heq⟩ := divide h₁ (h₂.pow n) m eq
  rw [smul_eq_mul] at heq
  have cancel (v : R) (hv : x^m * v = 0) : v = 0 := by
    apply h₁.pow m
    change x^m • v = x^m • (0:R)
    simpa using hv
  rcases isUnit_or_isUnit_one_sub_self e with h|h
  · have hm' := (I.mul_unit_mem_iff_mem h).mp (heq.symm ▸ ha : x^m * e ∈ I)
    exact .inr (le_bot_iff.mp fun v hv => cancel v (zero hm' hv))
  · have hb' : x^m * (1-e) = b := by rw [mul_sub,mul_one,heq,← he,add_sub_cancel_left]
    have hm' := (J.mul_unit_mem_iff_mem h).mp (hb'.symm ▸ hb : x^m * (1-e) ∈ J)
    exact .inl (le_bot_iff.mp fun v hv => cancel v ((mul_comm _ _).trans (zero hv hm')))

theorem nonempty [IsNoetherianRing R] (hd : (2 : ℕ∞) ≤ Module.depth R (maximalIdeal R) R) :
    ∃ p : PrimeSpectrum R, p.asIdeal ≠ maximalIdeal R := by
  obtain ⟨x,hx,_,_,hr,_⟩ := regular_pair hd
  by_contra! h
  have hz : IsNilpotent x := nilpotent_iff_mem_prime.mpr
    fun p hp => by rwa [show p = maximalIdeal R from h ⟨p,hp⟩]
  obtain ⟨n,hn⟩ := hz
  apply one_ne_zero (α := R)
  apply hr.pow n
  change x^n • (1:R) = x^n • (0:R)
  simp [hn]

theorem connected [IsNoetherianRing R] (hd : (2 : ℕ∞) ≤ Module.depth R (maximalIdeal R) R) :
    IsConnected {p : PrimeSpectrum R | p.asIdeal ≠ maximalIdeal R} := by
  refine ⟨nonempty hd,?_⟩
  rw [isPreconnected_closed_iff]
  rintro U V hU hV hc ⟨p,hp,hpU⟩ ⟨q,hq,hqV⟩
  obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal U).mp hU
  obtain ⟨J,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal V).mp hV
  have hz : I*J ≤ nilradical R := by
    apply (PrimeSpectrum.zeroLocus_eq_univ_iff _).mp
    rw [PrimeSpectrum.zeroLocus_mul]
    apply Set.eq_univ_of_forall
    intro z
    by_cases he : z.asIdeal = maximalIdeal R
    · left
      change I ≤ z.asIdeal
      rw [he]
      exact le_maximalIdeal (ne_top_of_le_ne_top p.isPrime.ne_top hpU)
    · exact hc he
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hz (I*J).fg_of_isNoetherianRing
  have h₀ : n ≠ 0 := by rintro rfl; simp at hn
  have hpow (L : Ideal R) (z : PrimeSpectrum R) : L ^ n ≤ z.asIdeal ↔ L ≤ z.asIdeal :=
    Ideal.IsPrime.pow_le_iff h₀
  have hz' : I^n * J^n = ⊥ := le_bot_iff.mp (by simpa only [mul_pow,Ideal.zero_eq_bot] using hn)
  by_contra he
  have hr : maximalIdeal R ≤ (I^n ⊔ J^n).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro K ⟨hK,hKp⟩
    obtain ⟨hI,hJ⟩ := sup_le_iff.mp hK
    suffices K = maximalIdeal R from this.ge
    exact Classical.byContradiction fun h => he ⟨⟨K,hKp⟩,h,(hpow I ⟨K,hKp⟩).mp hI,
      (hpow J ⟨K,hKp⟩).mp hJ⟩
  rcases no_separation hd hz' hr with h|h
  · exact he ⟨q,hq,(hpow I q).mp (by rw [h]; exact bot_le),hqV⟩
  · exact he ⟨p,hp,hpU,(hpow J p).mp (by rw [h]; exact bot_le)⟩

end NcCubic.Paper.ResidualZero.Hartogs
