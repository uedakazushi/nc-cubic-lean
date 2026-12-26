/- Projection via a graded map defined on the entire source Proj.
The irrelevant ideal need only lie in the radical of the extended ideal. -/
module

public import NcCubic.PaperCoverFlat
public import StacksFrontier.AlgebraicGeometry.ProjMapData.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Finite

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjShared (mapDomain)
open Stacks.AlgebraicGeometry.ProjTwistChain
universe u v w
variable {R S : Type u} [CommRing R] [CommRing S] {σ : Type v} {τ : Type w}
    [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (h : mapDomain 𝒜 ℬ f = ⊤)
    {s : R} (hs : s ∈ 𝒜 1)

def domainIso : AlgebraicGeometry.Proj ℬ ≅ (mapDomain 𝒜 ℬ f).toScheme :=
  (AlgebraicGeometry.Proj ℬ).topIso.symm ≪≫ (AlgebraicGeometry.Proj ℬ).isoOfEq h.symm

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem domainIso_ι : (domainIso f h).hom ≫ (mapDomain 𝒜 ℬ f).ι = 𝟙 _ := by
  simp [domainIso, Scheme.isoOfEq_hom, Scheme.homOfLE_ι]

def projMap : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜 := (domainIso f h).hom ≫ mapHom 𝒜 ℬ f

include hs in
theorem projMap_preimage :
    (projMap f h) ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen ℬ (f s) := by
  rw [projMap, Scheme.Hom.comp_preimage, mapHom_preimage_basicOpen 𝒜 ℬ f s 1 hs Nat.one_pos,
    ← Scheme.Hom.comp_preimage, domainIso_ι]
  rfl

theorem projMap_chart :
    (Proj.basicOpen ℬ (f s)).ι ≫ projMap f h = mapAwayHom 𝒜 ℬ f Nat.one_pos hs := by
  have hx : (Proj.basicOpen ℬ (f s)).ι ≫ (domainIso f h).hom =
      (AlgebraicGeometry.Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ f Nat.one_pos hs) := by
    rw [← cancel_mono (mapDomain 𝒜 ℬ f).ι, Category.assoc, domainIso_ι, Category.comp_id,
      Scheme.homOfLE_ι]
  rw [projMap, ← Category.assoc, hx, homOfLE_mapHom]

theorem projMap_restrict :
    projMap f h ∣_ Proj.basicOpen 𝒜 s =
      ((AlgebraicGeometry.Proj ℬ).isoOfEq (projMap_preimage f h hs)).hom ≫
      (Proj.basicOpenIsoSpec ℬ (f s) (GradedRingHom.map_mem f hs) Nat.one_pos).hom ≫
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫
      (Proj.basicOpenIsoSpec 𝒜 s hs Nat.one_pos).inv := by
  rw [← Iso.inv_comp_eq, ← cancel_mono (Proj.basicOpen 𝒜 s).ι]
  simp only [Scheme.isoOfEq_inv, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc,
    Proj.basicOpenIsoSpec_inv_ι, projMap_chart f h hs]
  rfl

theorem FreeOn.reindex {φ : R →+* S} {E F : Type*} (hf : FreeOn φ E) (e : E ≃ F) :
    FreeOn φ F := by
  let _ := φ.toAlgebra
  obtain ⟨b⟩ := hf
  exact ⟨b.reindex e⟩

theorem FreeOn.faithfullyFlat {φ : R →+* S} {E : Type*} [Nonempty E] (hf : FreeOn φ E) :
    φ.FaithfullyFlat := by
  let _ := φ.toAlgebra
  obtain ⟨b⟩ := hf
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr (Module.FaithfullyFlat.of_linearEquiv _ _ b.repr)

include hs in
theorem projMap_restrict_FFS {E : Type*} [Finite E] [Nonempty E] (hf : FreeOn (f : R →+* S) E) :
    IsFinite (projMap f h ∣_ Proj.basicOpen 𝒜 s) ∧ Flat (projMap f h ∣_ Proj.basicOpen 𝒜 s) ∧
      Surjective (projMap f h ∣_ Proj.basicOpen 𝒜 s) := by
  have ha := free_away f hf hs
  let g := CommRingCat.ofHom (Away.map f s)
  have : IsFinite (Spec.map g) := (IsFinite.SpecMap_iff g).mpr ha.finite
  obtain ⟨hf',hs'⟩ := (flat_and_surjective_SpecMap_iff g).mpr ha.faithfullyFlat
  rw [projMap_restrict f h hs]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem projMap_FFS {E : Type*} [Finite E] [Nonempty E] (hf : FreeOn (f : R →+* S) E)
    {ι : Type*} (x : ι → R) (hx : ∀ i, x i ∈ 𝒜 1)
    (hc : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤) :
    IsFinite (projMap f h) ∧ Flat (projMap f h) ∧ Surjective (projMap f h) := by
  have : IsZariskiLocalAtTarget @IsFinite.{u} := AlgebraicGeometry.isZariskiLocalAtTarget_isFinite
  have : IsZariskiLocalAtTarget @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat
  have hi := fun i => projMap_restrict_FFS f h (hx i) hf
  let U := fun i => Proj.basicOpen 𝒜 (x i)
  exact ⟨(IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) U hc).mpr
      (fun i => (hi i).1),
    (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) U hc).mpr
      (fun i => (hi i).2.1),
    (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Surjective) U hc).mpr
      (fun i => (hi i).2.2)⟩

end NcCubic.Paper.CriticalCover
