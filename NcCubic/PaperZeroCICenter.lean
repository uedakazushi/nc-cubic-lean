/- At u = 0 the permitted variations do not change the partials with
respect to any block coordinate. Smooth fixed planes therefore exclude
all projective critical points there, also over field extensions. -/
module

public import NcCubic.PaperZeroCIParameters

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial CriticalCover
open Parametric (value)
open BlockRank (Potentials Poly)
open PlaneGradient (restrict restrict_deriv)

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)
    {L : Type} [Field L] [Algebra ℂ L] (p : Coeff k m → L)

theorem variation_zero (φ : BlockPoly m →ₐ[ℂ] L) (hu : ∀ j, φ (X (.inr j)) = 0)
    (v : variations k m) (s : Fin k) (i : Fin 3) : φ (blockMap s i v) = 0 := by
  have he : φ = (φ.comp (rename Sum.inl)).comp
      (aeval (Sum.elim X 0) : BlockPoly m →ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
    apply MvPolynomial.algHom_ext
    rintro (a | j) <;> simp [hu]
  change φ (pderiv (.inl i) (v.val s)) = 0
  calc
    _ = (φ.comp (rename Sum.inl)) (restrict (pderiv (.inl i) (v.val s))) :=
      DFunLike.congr_fun he _
    _ = 0 := by rw [← restrict_deriv,(v.property s).2,map_zero,map_zero]

include h in
theorem block_vertex (φ : BlockPoly m →ₐ[ℂ] L) (hu : ∀ j, φ (X (.inr j)) = 0)
    (s : Fin k) (hz : ∀ i, value p φ (blockMap s i f)
      (fun t => blockMap s i (basis k m t)) = 0) (a : Fin 3 ⊕ Fin m) : φ (X a) = 0 := by
  have hh : Ideal.span (Set.range (blockGrad (f s))) ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro i
    change φ (blockMap s i f) = 0
    simpa only [value,variation_zero φ hu,mul_zero,Finset.sum_const_zero,add_zero] using hz i
  have hp := RingHom.ker_isPrime φ
  have he : vanishingIdeal ℂ ({0} : Set (Fin 3 ⊕ Fin m → ℂ)) ≤ RingHom.ker φ := by
    rw [← (parameters_of_quadrics _ _ (block_quadrics (h.1 s) (h.2 s))).radical,
      Ideal.ofList_append,ideal_enumerate,ideal_enumerate]
    refine (Ideal.radical_mono (sup_le hh ?_)).trans hp.radical.le
    rw [Ideal.span_le,Set.range_subset_iff]
    exact fun j => hu j
  exact he (by rw [mem_vanishingIdeal_singleton_iff]; simp)

theorem grad_eq (φ : Poly k m →ₐ[ℂ] L) (s : Fin k) (i : Fin 3) (v : Potentials k m) :
    φ (gradMap (s,i) v) = (φ.comp (rename (blockVariable s))) (blockMap s i v) :=
  congrArg φ (allGrad_eq v s i)

include h in
theorem active_center (φ : Poly k m →ₐ[ℂ] L) (hx : ∃ a, φ (X a) ≠ 0)
    (hz : ∀ i, value p φ (gradMap i f) (fun t => gradMap i (basis k m t)) = 0) :
    ∃ j, φ (X (.inr j)) ≠ 0 := by
  by_contra! hu
  obtain ⟨⟨s,i⟩ | j,ha⟩ := hx
  · let ψ := φ.comp (rename (blockVariable s))
    have hu' : ∀ j, ψ (X (.inr j)) = 0 := by simp [ψ,blockVariable,hu]
    have hz' (a) : value p ψ (blockMap s a f) (fun t => blockMap s a (basis k m t)) = 0 := by
      simpa only [value,grad_eq] using hz (s,a)
    exact ha (by simpa [ψ,blockVariable] using block_vertex h p ψ hu' s hz' (.inl i))
  · exact ha (hu j)

end NcCubic.Paper.ResidualZero
