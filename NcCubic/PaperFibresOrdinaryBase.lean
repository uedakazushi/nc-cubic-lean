/- The degree-zero structure map of Proj, calculated on global
sections. This allows us to compare reindexings over the original
coefficient scheme. -/
module
public import NcCubic.PaperFibresOrdinaryChange

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 ℬ : ℕ → σ} [GradedRing 𝒜] [GradedRing ℬ]

namespace Reindex
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

def zeroMap : CommRingCat.of (𝒜 0) ⟶ Γ(Proj 𝒜, ⊤) :=
  CommRingCat.ofHom (fromZeroRingHom 𝒜 _) ≫ Proj.awayToSection 𝒜 1 ≫
    (Proj 𝒜).presheaf.map (homOfLE (Proj.basicOpen_one 𝒜).ge).op

theorem toSpecZero_eq : Proj.toSpecZero 𝒜 =
    (Proj 𝒜).toSpecΓ ≫ Spec.map (zeroMap 𝒜) := by
  rw [Proj.toSpecZero,Proj.basicOpenToSpec,Scheme.isoOfEq_inv,
    Category.assoc (Proj.basicOpen 𝒜 1).toSpecΓ,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    Scheme.Opens.toSpecΓ_top,Category.assoc (⊤ : (Proj 𝒜).Opens).ι,← Scheme.topIso_hom,
    Iso.inv_hom_id_assoc,zeroMap,Spec.map_comp,Spec.map_comp,Category.assoc]

theorem zeroMap_val (x : 𝒜 0) (p : (⊤ : (Proj 𝒜).Opens)) :
    (((zeroMap 𝒜) x).val p).val =
      Localization.mk x.val (1 : p.1.1.toIdeal.primeCompl) := rfl

end Reindex
end NcCubic.Paper.Fibres.Weighted
