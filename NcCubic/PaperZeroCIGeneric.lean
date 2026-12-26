/- An explicit Zariski-generic quantifier for the affine coefficient
space: a single nonzero polynomial cuts out the exceptional subset.
Its nonvanishing locus meets every nonempty principal open. -/
module

public import NcCubic.Statement
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial

variable {τ : Type}

def Generally (P : (τ → ℂ) → Prop) : Prop :=
  ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧ ∀ p, eval p g ≠ 0 → P p

namespace Generally

variable {P Q : (τ → ℂ) → Prop}

theorem of_forall (h : ∀ p, P p) : Generally P := ⟨1,one_ne_zero,fun p _ => h p⟩

theorem mono (h : Generally P) (e : ∀ p, P p → Q p) : Generally Q := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg,fun p hp => e p (h p hp)⟩

theorem and (h : Generally P) (h' : Generally Q) : Generally fun p => P p ∧ Q p := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨u,hu,h'⟩ := h'
  refine ⟨g*u,mul_ne_zero hg hu,fun p hp => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hp
  exact ⟨h p hp.1,h' p hp.2⟩

theorem all {ι : Type} [Fintype ι] {P : ι → (τ → ℂ) → Prop}
    (h : ∀ i, Generally (P i)) : Generally fun p => ∀ i, P i p := by
  unfold Generally at h
  choose g hg he using h
  refine ⟨∏ i, g i,Finset.prod_ne_zero_iff.mpr (fun i _ => hg i),fun p hp i => ?_⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at hp
  exact he i p (hp i (Finset.mem_univ _))

theorem exists_point (h : Generally P) : ∃ p, P p := by
  obtain ⟨g,hg,h⟩ := h
  by_contra! hn
  apply hg
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply MvPolynomial.funext
  intro p
  rw [map_zero]
  by_contra e
  exact hn p (h p e)

theorem dense (h : Generally P) (g : MvPolynomial τ ℂ) (hg : g ≠ 0) :
    ∃ p, P p ∧ eval p g ≠ 0 :=
  (h.and (Q := fun p => eval p g ≠ 0) ⟨g,hg,fun _ e => e⟩).exists_point

end Generally
end NcCubic.Paper.ResidualZero
