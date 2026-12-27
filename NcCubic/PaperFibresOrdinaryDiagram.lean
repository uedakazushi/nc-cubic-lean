/- The two ordinary rational first-integral maps over the same
coefficient field and their compatibility on the domains of definition. -/
module
public import NcCubic.PaperFibresOverRational
public import NcCubic.PaperFibresOrdinaryGeometry

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option maxHeartbeats 130000

variable {k n : ℕ} {F : Poly (k+1) 0} {f : Potentials (k+1) 0}
    (hf : ∀ s, (f s).IsHomogeneous 3)

open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.RelativeProj (topIso_inv_isoOfEq_hom_ι mapHomOfTop)

theorem ordinary_integral_over {K M : ℕ} (p : Base k 0 → Poly K M) (hp : Graded p) :
    ordinaryIntegralMap p hp ≫ ordinaryToCoeff k = (domain p hp).ι ≫ ambientToCoeff K M := by
  rw [ordinaryIntegralMap,Category.assoc,ordinaryIso_over,integralMap_over]

theorem ordinary_cubic_over :
    ordinaryCubicMap F hf ≫ ordinaryToCoeff k = (cubicDomain F hf).ι ≫ cubicToCoeff F := by
  rw [ordinaryCubicMap,Category.assoc,ordinaryIso_over,cubicMap_over]

theorem ordinary_base_comparison (k : ℕ) :
    mapHom _ _ (gradedRestriction k 0) =
      (mapDomain _ _ (gradedRestriction k 0)).ι ≫ inclusion k 0 := by
  let e : scheme k 0 ≅ (mapDomain _ _ (gradedRestriction k 0)).toScheme :=
    (Scheme.topIso _).symm ≪≫ (scheme k 0).isoOfEq (base_top k 0).symm
  have h : e.hom ≫ (mapDomain _ _ (gradedRestriction k 0)).ι = 𝟙 _ := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact topIso_inv_isoOfEq_hom_ι _ _ (gradedRestriction k 0) (base_top k 0)
  rw [← cancel_epi e.hom,← Category.assoc e.hom (mapDomain _ _ (gradedRestriction k 0)).ι,
    h,Category.id_comp,← base_inclusion]
  simp only [e,mapHomOfTop,Iso.trans_hom,Iso.symm_hom,Category.assoc]

theorem ordinary_map_square (hs : F = ∑ s, part f s) :
    ∃ e : (fromCubic F ⁻¹ᵁ domain (system f) (weight_system hf)).toScheme ≅
        (cubicMap F hf ⁻¹ᵁ mapDomain _ _ (gradedRestriction k 0)).toScheme,
    e.hom ≫ (cubicMap F hf ⁻¹ᵁ mapDomain _ _ (gradedRestriction k 0)).ι ≫
        ordinaryCubicMap F hf ≫ ordinaryInclusion k =
      (fromCubic F ∣_ domain (system f) (weight_system hf)) ≫
        ordinaryIntegralMap (system f) (weight_system hf) := by
  obtain ⟨e,h⟩ := square hs hf
  rw [ordinary_base_comparison,morphismRestrict_ι_assoc] at h
  refine ⟨e,?_⟩
  rw [ordinaryCubicMap,Category.assoc (cubicMap F hf),ordinary_square]
  exact (reassoc_of% h) (ordinaryIso (k+1)).hom

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf)

def ordinaryTotal (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf) :
    (ambient (k+1) 0).PartialMap (ordinaryScheme (k+1)) :=
  (total hf hF hp hi).compHom (ordinaryIso (k+1)).hom

theorem ordinary_total_dom (hd : (total hf hF hp hi).toRationalMap.IsDominant) :
    (ordinaryTotal hf hF hp hi).toRationalMap.IsDominant := by
  have := (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp hd
  apply (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
  change IsDominant ((total hf hF hp hi).hom ≫ (ordinaryIso (k+1)).hom)
  infer_instance

theorem ordinary_rational_over :
    let S := Spec (CommRingCat.of ℂ)
    let _ : (ambient (k+1) 0).Over S := ⟨ambientToCoeff (k+1) 0⟩
    let _ : (cubic F).Over S := ⟨cubicToCoeff F⟩
    let _ : (ordinaryScheme (k+1)).Over S := ⟨ordinaryToCoeff (k+1)⟩
    let _ : (ordinaryScheme k).Over S := ⟨ordinaryToCoeff k⟩
    (ordinaryTotal hf hF hp hi).toRationalMap.IsOver S ∧
    (ordinaryRestricted hf hF hp hi).toRationalMap.IsOver S ∧
    (ordinaryInclusion k).IsOver S ∧ (Join.inclusion (cubicIdeal F)).IsOver S := by
  intro S _ _ _ _
  let _ : (scheme (k+1) 0).Over S := ⟨toCoeff (k+1) 0⟩
  let _ : (scheme k 0).Over S := ⟨toCoeff k 0⟩
  obtain ⟨ht,hr,_,hc⟩ := rational_over hf hF hp hi
  have ha : (ordinaryIso (k+1)).hom.IsOver S := ⟨ordinaryIso_over (k+1)⟩
  have hb : (ordinaryIso k).hom.IsOver S := ⟨ordinaryIso_over k⟩
  refine ⟨?_,?_,⟨ordinary_over k⟩,hc⟩
  · rw [ordinaryTotal,Scheme.RationalMap.compHom_toRationalMap]
    infer_instance
  · rw [ordinaryRestricted,Scheme.RationalMap.compHom_toRationalMap]
    infer_instance

end NcCubic.Paper.Fibres.Weighted
