/- Compatibility of the reindexing isomorphism with the structure
maps defined by the original coefficient maps to degree zero. -/
module
public import NcCubic.PaperFibresOrdinaryBase
public import NcCubic.PaperFibresOrdinaryScheme

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 ℬ : ℕ → σ} [GradedRing 𝒜] [GradedRing ℬ]

namespace Reindex
variable (h : Reindex 𝒜 ℬ) (g : Reindex ℬ 𝒜)


variable {R : Type} [CommRing R] (a : R →+* 𝒜 0) (b : R →+* ℬ 0)
    (e : ∀ r, (a r).val = (b r).val)

def structureMap : Proj 𝒜 ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a)

include e in
theorem scalar (r : R) :
    (h.iso g).hom.appTop (zeroMap ℬ (b r)) = zeroMap 𝒜 (a r) := by
  apply Subtype.ext
  funext p
  apply val_injective
  let q : (⊤ : (Proj ℬ).Opens) := ⟨h.onPoints p.1,trivial⟩
  change (g.transferHom _ ((zeroMap ℬ (b r)).val q)).val = _
  rw [transferHom_val,zeroMap_val,zeroMap_val,e]

include e in
theorem compatible :
    (h.iso g).hom ≫ structureMap b = structureMap a := by
  have eq : CommRingCat.ofHom b ≫ zeroMap ℬ ≫ (h.iso g).hom.appTop =
      CommRingCat.ofHom a ≫ zeroMap 𝒜 := by
    ext r : 2
    exact h.scalar g a b e r
  rw [structureMap,structureMap,toSpecZero_eq,toSpecZero_eq,
    Category.assoc,Category.assoc,Scheme.toSpecΓ_naturality_assoc,
    ← Spec.map_comp,← Spec.map_comp,← Spec.map_comp,Category.assoc,eq]

def overIso : Over.mk (structureMap a) ≅ Over.mk (structureMap b) :=
  Over.isoMk (h.iso g) (h.compatible g a b e)

end Reindex
end NcCubic.Paper.Fibres.Weighted
