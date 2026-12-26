/- Sheafification carries degree-preserving module isomorphisms to isomorphisms. -/
module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwist
public import StacksFrontier.AlgebraicGeometry.ProjSheafFunctoriality.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover.Adjunction
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (associatedModuleSheaf)
open Stacks.AlgebraicGeometry.ProjSheafFunctoriality
open DirectSum
open Stacks.GradedLocalization

variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (𝒨 : ℤ → Submodule ℤ M) (𝒩 : ℤ → Submodule ℤ N)
    [Decomposition 𝒩] [SetLike.GradedSMul 𝒜 𝒩]
    (e : M ≃ₗ[R] N) (he : ∀ i x, x ∈ 𝒨 i ↔ e x ∈ 𝒩 i)

include he in
theorem internal_of_equiv : DirectSum.IsInternal 𝒨 := by
  let E := (e.symm.toAddEquiv.toIntLinearEquiv).toLinearMap
  have h : 𝒨 = fun i => (𝒩 i).map E := by
    ext i x
    rw [he]
    constructor
    · intro hx
      exact ⟨e x,hx,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      exact (e.apply_symm_apply y).symm ▸ hy
  have hN := DirectSum.Decomposition.isInternal 𝒩
  rw [h]
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LinearMap.iSupIndep_map E e.symm.injective hN.submodule_iSupIndep) ?_
  rw [← Submodule.map_iSup, hN.submodule_iSup_eq_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.symm.surjective

omit [AddSubgroupClass σ R] [GradedRing 𝒜] [Decomposition 𝒩] in
include he in
theorem gradedSMul_of_equiv : SetLike.GradedSMul 𝒜 𝒨 := by
  constructor
  intro i j a b ha hb
  rw [he, map_smul]
  exact SetLike.GradedSMul.smul_mem ha ((he j b).mp hb)

variable [Decomposition 𝒨] [SetLike.GradedSMul 𝒜 𝒨]

omit [Decomposition 𝒨] in
theorem associatedMap_id_of_eq (φ : M →ₗ[R] M)
    (hφ : ∀ i x, x ∈ 𝒨 i → φ x ∈ 𝒨 i) (h : φ = LinearMap.id) :
    associatedModuleSheafMap 𝒜 𝒨 𝒨 φ hφ = 𝟙 _ := by
  subst φ
  exact associatedModuleSheafMap_id 𝒜 𝒨

def sheafIsoOfGradedEquiv :
    associatedModuleSheaf 𝒜 𝒨 ≅ associatedModuleSheaf 𝒜 𝒩 where
  hom := associatedModuleSheafMap 𝒜 𝒨 𝒩 e.toLinearMap (fun i x => (he i x).mp)
  inv := associatedModuleSheafMap 𝒜 𝒩 𝒨 e.symm.toLinearMap
    (fun i y hy => (he i _).mpr (by simpa using hy))
  hom_inv_id := by
    rw [← associatedModuleSheafMap_comp]
    exact associatedMap_id_of_eq 𝒜 𝒨 _ _ e.symm_comp
  inv_hom_id := by
    rw [← associatedModuleSheafMap_comp]
    exact associatedMap_id_of_eq 𝒜 𝒩 _ _ e.comp_symm

end NcCubic.Paper.CriticalCover.Adjunction
