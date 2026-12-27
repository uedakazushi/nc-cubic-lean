/- A graded map compatible with coefficients induces a morphism
over the same coefficient scheme. -/
module
public import NcCubic.PaperFibresOrdinaryOver
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted.Reindex
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {A B σ τ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ℬ : ℕ → τ} [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ)
    (h : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {R : Type} [CommRing R] (a : R →+* 𝒜 0) (b : R →+* ℬ 0)
    (e : ∀ r, φ (a r).val = (b r).val)

include e in
theorem map_scalar (r : R) :
    (Proj.map φ h).appTop (zeroMap 𝒜 (a r)) = zeroMap ℬ (b r) := by
  apply Subtype.ext
  funext p
  apply val_injective
  let q : (⊤ : (Proj 𝒜).Opens) := ⟨ProjectiveSpectrum.comap φ h p.1,trivial⟩
  change (localRingHom φ _ p.1.asHomogeneousIdeal.toIdeal rfl
    ((zeroMap 𝒜 (a r)).val q)).val = _
  rw [val_localRingHom,zeroMap_val,zeroMap_val,Localization.localRingHom_mk]
  congr 1
  · exact e r
  · exact Subtype.ext (map_one φ)

include e in
theorem map_over :
    Proj.map φ h ≫ structureMap a = structureMap b := by
  have eq : CommRingCat.ofHom a ≫ zeroMap 𝒜 ≫ (Proj.map φ h).appTop =
      CommRingCat.ofHom b ≫ zeroMap ℬ := by
    ext r : 2
    exact map_scalar φ h a b e r
  rw [structureMap,structureMap,toSpecZero_eq,toSpecZero_eq,
    Category.assoc,Category.assoc,Scheme.toSpecΓ_naturality_assoc,
    ← Spec.map_comp,← Spec.map_comp,← Spec.map_comp,Category.assoc,eq]

end NcCubic.Paper.Fibres.Weighted.Reindex
