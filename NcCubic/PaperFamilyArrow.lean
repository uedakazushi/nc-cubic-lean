/- Restriction of a global projective morphism to the standard affine
charts, including the maps on rings. -/
module
public import NcCubic.PaperFamilyCoeffChart
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {R S σ τ : Type} [CommRing R] [CommRing S]
  [SetLike σ R] [SetLike τ S] [AddSubgroupClass σ R] [AddSubgroupClass τ S]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ)
  (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
  {s : R} (hs : s ∈ 𝒜 1)

set_option backward.isDefEq.respectTransparency false in
theorem projMap_restrict :
    Proj.map f hf ∣_ Proj.basicOpen 𝒜 s =
      (Proj.basicOpenIsoSpec ℬ (f s) (GradedRingHom.map_mem f hs) Nat.one_pos).hom ≫
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫
      (Proj.basicOpenIsoSpec 𝒜 s hs Nat.one_pos).inv := by
  rw [← Iso.inv_comp_eq,← cancel_mono (Proj.basicOpen 𝒜 s).ι]
  simp only [Category.assoc,morphismRestrict_ι,Proj.basicOpenIsoSpec_inv_ι]
  exact Proj.awayι_comp_map f hf Nat.one_pos s hs

variable {A B : Type} [CommRing A] [CommRing B]
    (i : Away 𝒜 s ≃+* A) (j : Away ℬ (f s) ≃+* B) (a : A →+* B)
    (h : ∀ p, j (Away.map f s p) = a (i p))

include h in
theorem ringEquiv_square :
    Spec.map (CommRingCat.ofHom (Away.map f s)) =
      (Scheme.Spec.mapIso j.symm.toCommRingCatIso.op).hom ≫
        Spec.map (CommRingCat.ofHom a) ≫ (Scheme.Spec.mapIso i.symm.toCommRingCatIso.op).inv := by
  have he : Away.map f s = j.symm.toRingHom.comp (a.comp i.toRingHom) := by
    apply RingHom.ext
    intro p
    exact (j.eq_symm_apply).mpr (h p)
  rw [he,CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp]
  rfl

end NcCubic.Paper.Family
