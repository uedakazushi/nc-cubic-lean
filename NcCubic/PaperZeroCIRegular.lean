/- The total cubic is a non-zero-divisor on the homogeneous coordinate
ring of Δ. A field over the generic point of the parameter space cannot
contain a singular point of the affine cone away from its vertex. -/
module

public import NcCubic.PaperZeroCIDifferentials
public import NcCubic.PaperZeroCIFiber
public import NcCubic.PaperSupport

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial KaehlerDifferential CriticalCover
open BlockRank (Potentials Poly)
open PlaneGradient (total total_homogeneous)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)
    {L : Type} [Field L] [Algebra ℂ L]

theorem all_partials {F : Poly k m} (φ : Poly k m →ₐ[ℂ] L)
    (hi : Function.Injective (φ.comp (rename Sum.inr)))
    (hA : ∀ i : Fin k × Fin 3, φ (pderiv (.inl i) F) = 0) (hF : φ F = 0) :
    ∀ i, φ (pderiv i F) = 0 := by
  have he := (chain_D φ F).symm.trans (by rw [hF,map_zero])
  rw [Fintype.sum_sum_type] at he
  simp only [hA, zero_smul, Finset.sum_const_zero, zero_add] at he
  have hD : LinearIndependent L (fun j : Fin m => D ℂ L (φ (X (.inr j)))) := by
    simpa only [AlgHom.comp_apply,rename_X] using independent_D _ hi
  rintro (i|j)
  · exact hA i
  · rw [Fintype.linearIndependent_iff] at hD
    specialize hD (fun j : Fin m => φ (pderiv (.inr j) F))
    refine hD ?_ j
    exact he

theorem vertex {F : Poly k m} (hF : F.IsHomogeneous 3) (hs : Degeneracy.Isolated F)
    {R : Type} [CommRing R] [IsDomain R] (φ : Poly k m →+* R)
    (hp : ∀ i, φ (pderiv i F) = 0) (a : BlockIndex k m) : φ (X a) = 0 := by
  have hh : Ideal.span (Set.range fun i => pderiv i F) ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.range_subset_iff]
    exact fun i => hp i
  have hrad := (Ideal.radical_mono hh).trans (RingHom.ker_isPrime φ).radical.le
  rw [GradientSyzygy.cubic_gradient_radical F hF hs] at hrad
  exact hrad (by rw [mem_vanishingIdeal_singleton_iff]; simp)

theorem regular (hm : 0 < m) (hs : Degeneracy.Isolated (total f)) :
    IsRegular (Ideal.Quotient.mk (deltaIdeal h).toIdeal (total f)) := by
  let A := MvPolynomial (Fin m) ℂ
  let I := (deltaIdeal h).toIdeal
  let _ := (parameterMap Sum.inr I).toAlgebra
  obtain ⟨_,B,_,_⟩ := total_basis h
  have : Module.Free A (Poly k m ⧸ I) := Module.Free.of_basis B
  refine regular_of_generic ℂ A _ ?_
  intro L _ _ φ hi hF
  let ψ := φ.comp (Ideal.Quotient.mkₐ ℂ I)
  have hg : ∀ i : Fin k × Fin 3, ψ (pderiv (.inl i) (total f)) = 0 := by
    intro i
    change φ (Ideal.Quotient.mk I (allGrad f i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr
      (show allGrad f i ∈ I from Ideal.subset_span ⟨i,rfl⟩),map_zero]
  have hu : Function.Injective (ψ.comp (rename Sum.inr)) := hi
  let j : Fin m := ⟨0,hm⟩
  have hx := vertex (total_homogeneous f h.1) hs ψ.toRingHom (all_partials ψ hu hg hF) (.inr j)
  apply X_ne_zero (R := ℂ) j
  apply hu
  rw [map_zero,AlgHom.comp_apply,rename_X]
  exact hx

end NcCubic.Paper.ResidualZero
