/- The image of Proj for a surjective graded map on every
homogeneous prime, including the nonclosed points. -/
module
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted.Reindex
open AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

variable {A B σ τ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ℬ : ℕ → τ} [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ)
    (h : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)

theorem mem_range_iff (hφ : Function.Surjective φ) (x : Proj 𝒜) :
    x ∈ Set.range (Proj.map φ h) ↔ RingHom.ker φ ≤ x.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨p,rfl⟩ z hz
    change φ z ∈ p.asHomogeneousIdeal.toIdeal
    rw [RingHom.mem_ker] at hz
    rw [hz]
    exact zero_mem _
  intro hx
  let P := x.asHomogeneousIdeal.map φ
  have he : P.comap φ = x.asHomogeneousIdeal := by
    apply HomogeneousIdeal.ext
    exact (Ideal.comap_map_of_surjective φ hφ _).trans (sup_eq_left.mpr hx)
  have hir : ¬HomogeneousIdeal.irrelevant ℬ ≤ P := by
    intro hP
    apply x.not_irrelevant_le
    rw [← he,HomogeneousIdeal.irrelevant_le]
    exact fun d hd _ hz => hP (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hd (φ.map_mem hz))
  exact ⟨⟨P,Ideal.map_isPrime_of_surjective hφ hx,hir⟩,ProjectiveSpectrum.ext he⟩

end NcCubic.Paper.Fibres.Weighted.Reindex
