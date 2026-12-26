/- A curve component in each ternary plane, with a line for the zero restriction. -/
module
public import NcCubic.CubicLocus
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Multiplicity

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ τ : Type} {g p : MvPolynomial σ ℂ}

/-- Passing to the homogeneous core of the principal prime isolates
all copies of the factor, even if it is repeated. -/
theorem homogeneous_factor {d : ℕ} (hg : g.IsHomogeneous d) (hne : g ≠ 0)
    (hp : Prime p) (hd : p ∣ g) : p.IsHomogeneous p.totalDegree := by
  let M := Ideal.span {p}
  have hm : M.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let K := M.homogeneousCore (homogeneousSubmodule σ ℂ)
  have hk : K.toIdeal.IsPrime := hm.homogeneousCore
  have hg' : g ∈ K.toIdeal := Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    (𝒜 := homogeneousSubmodule σ ℂ) (I := M) ⟨d,hg⟩ (Ideal.mem_span_singleton.mpr hd)
  obtain ⟨l,hl,hpl⟩ := (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hne).exists_eq_pow_mul_and_not_dvd
  rw [hl] at hg'
  have hpk : p ∈ K.toIdeal := hk.mem_of_pow_mem _ ((hk.mem_or_mem hg').resolve_right fun h =>
    hpl (Ideal.mem_span_singleton.mp (Ideal.toIdeal_homogeneousCore_le _ M h)))
  have he : homogeneousComponent p.totalDegree p = p := by
    refine Eq.trans ?_ (sum_homogeneousComponent p)
    symm
    apply Finset.sum_eq_single p.totalDegree
    · intro j hj hne
      by_contra h
      have hj' := homogeneousComponent_mem_of_mem K.isHomogeneous hpk j
      have hd' : p ∣ homogeneousComponent j p :=
        Ideal.mem_span_singleton.mp (Ideal.toIdeal_homogeneousCore_le _ M hj')
      have hu := totalDegree_le_of_dvd_of_isDomain hd' h
      rw [(homogeneousComponent_isHomogeneous j p).totalDegree h] at hu
      rw [Finset.mem_range] at hj
      omega
    · simp
  have htop := homogeneousComponent_isHomogeneous p.totalDegree p
  rw [he] at htop
  exact htop

theorem prime_rename {f : σ → τ} (hf : Function.Injective f) (hp : Prime p) :
    Prime (rename f p) := by
  let e := Equiv.ofInjective f hf
  have he : Prime (renameEquiv ℂ e p) := (MulEquiv.prime_iff (renameEquiv ℂ e)).mpr hp
  have hr := (prime_rename_iff (Set.range f)).mpr he
  rw [renameEquiv_apply, rename_rename] at hr
  exact hr

/-- A component of a nonzero ternary cubic or a line in the zero case. -/
structure Curve (g p : MvPolynomial (Fin 3) ℂ) : Prop where
  prime : Prime p
  homogeneous : ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d
  divides : p ∣ g
  line : g = 0 → p = X 0

theorem curve_exists (g : MvPolynomial (Fin 3) ℂ) (hg : g.IsHomogeneous 3) :
    ∃ p, Curve g p := by
  by_cases h : g = 0
  · subst g
    exact ⟨X 0, X_prime, ⟨1, Nat.one_pos, isHomogeneous_X _ _⟩, dvd_zero _, fun _ => rfl⟩
  have hn : ¬IsUnit g := by
    intro hu
    have hd := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hg.totalDegree h] at hd
    contradiction
  obtain ⟨p,hp,hpg⟩ := WfDvdMonoid.exists_irreducible_factor hn h
  have hne : 0 < p.totalDegree := by
    by_contra! he
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
    have hz : p.coeff 0 ≠ 0 := by
      intro h0
      exact hp.ne_zero (hc.trans (by rw [h0,map_zero]))
    exact hp.not_isUnit (hc.symm ▸ (isUnit_iff_ne_zero.mpr hz).map C)
  exact ⟨p,hp.prime,⟨_,hne,homogeneous_factor hg h hp.prime hpg⟩,hpg,fun e => (h e).elim⟩

end NcCubic.Join
