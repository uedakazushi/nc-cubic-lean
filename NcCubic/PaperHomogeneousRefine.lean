/- Affine and principal-open refinements at a field-valued point.
The test algebra of the refined family is still of finite type. -/
module
public import NcCubic.PaperToricDimension
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

@[expose] public noncomputable section
namespace NcCubic.Paper.Point
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
variable {K B : Type} [Field K] [Algebra ℂ K] [CommRing B] [Algebra ℂ B]

theorem affine_neighborhood (p : Point f K) : ∃ U : X.affineOpens, p.In U.val := by
  let x : PrimeSpectrum K := Classical.arbitrary _
  obtain ⟨_,⟨U,hU,rfl⟩,h,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (TopologicalSpace.Opens.mem_top (p.hom x)) (⊤ : X.Opens).isOpen
  refine ⟨⟨U,hU⟩,?_⟩
  intro y _
  rw [Subsingleton.elim y x]
  exact h

theorem principal (p : Point f B) (e : B →ₐ[ℂ] K) (U : X.Opens) (hp : (p.map e).In U) :
    ∃ r : B, IsUnit (e r) ∧
      (p.map (IsScalarTower.toAlgHom ℂ B (Localization.Away r))).In U := by
  let x : PrimeSpectrum K := Classical.arbitrary _
  let y := PrimeSpectrum.comap e.toRingHom x
  have hy : y ∈ p.hom ⁻¹ᵁ U := hp (TopologicalSpace.Opens.mem_top x)
  obtain ⟨_,⟨r,rfl⟩,hr,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hy (p.hom ⁻¹ᵁ U).isOpen
  have he : e r ≠ 0 := by
    intro hz
    have hm : e r ∈ x.asIdeal := hz ▸ x.asIdeal.zero_mem
    exact (PrimeSpectrum.mem_basicOpen r y).mp hr hm
  refine ⟨r,he.isUnit,?_⟩
  intro z _
  apply hsub
  have hz : PrimeSpectrum.comap (algebraMap B (Localization.Away r)) z ∈
      Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r))) := ⟨z,rfl⟩
  rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r] at hz

theorem refine_affine [Algebra.FiniteType ℂ B] (p : Point f B) (e : B →ₐ[ℂ] K)
    (U : X.Opens) (hp : (p.map e).In U) :
    ∃ (C : Type) (_r : CommRing C) (_a : Algebra ℂ C) (_h : Algebra.FiniteType ℂ C)
      (α : B →ₐ[ℂ] C) (β : C →ₐ[ℂ] K), (p.map α).In U ∧ β.comp α = e := by
  obtain ⟨r,hr,h⟩ := p.principal e U hp
  have hfin : Algebra.FiniteType ℂ (Localization.Away r) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  refine ⟨Localization.Away r, inferInstance,inferInstance,hfin,_,IsLocalization.Away.liftAlgHom r hr,
    h,?_⟩
  apply AlgHom.ext
  intro b
  exact IsLocalization.Away.lift_eq r hr b

end NcCubic.Paper.Point
