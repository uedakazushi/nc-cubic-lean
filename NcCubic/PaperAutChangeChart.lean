/- Pullback of the target coordinate ratios along an actual scheme
automorphism induced by a matrix. -/
module
public import NcCubic.PaperAutAction

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory MvPolynomial Family
open CommRingCat (ofHom)
open DegreeOneChart (dehom dehom_of_mem dehom_self)
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

section
variable {A σ R : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} [CommRing R]
  (ψ : 𝒜 →+*ᵍ 𝒜)
  (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
  (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (a : Away 𝒜 f →+* R) (b : Away 𝒜 g →+* R)
  (h : Spec.map (ofHom a) ≫ Proj.awayι 𝒜 f hf Nat.one_pos ≫ Proj.map ψ hψ =
      Spec.map (ofHom b) ≫ Proj.awayι 𝒜 g hg Nat.one_pos)

include h in
theorem chart_unit : IsUnit (a (dehom 𝒜 hf (ψ g))) := by
  have hg' : ψ g ∈ 𝒜 1 := ψ.map_mem hg
  have he : dehom 𝒜 hf (ψ g) = Away.isLocalizationElem hf hg' := by
    rw [dehom_of_mem _ _ hg']
    change _ = Away.mk _ _ 1 ((ψ g)^1) _
    simp
  rw [he,← PrimeSpectrum.basicOpen_eq_top_iff_isUnit]
  change Spec.map (ofHom a) ⁻¹ᵁ PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hg') = ⊤
  rw [← Proj.awayι_preimage_basicOpen 𝒜 hf Nat.one_pos hg' Nat.one_pos,
    ← Proj.map_preimage_basicOpen ψ hψ]
  change (Spec.map (ofHom a) ≫ Proj.awayι 𝒜 f hf Nat.one_pos ≫ Proj.map ψ hψ) ⁻¹ᵁ
    Proj.basicOpen 𝒜 g = ⊤
  rw [h,← Proj.opensRange_awayι 𝒜 g hg Nat.one_pos]
  change Spec.map (ofHom b) ⁻¹ᵁ
    (Proj.awayι 𝒜 g hg Nat.one_pos ⁻¹ᵁ (Proj.awayι 𝒜 g hg Nat.one_pos).opensRange) = ⊤
  rw [Scheme.Hom.preimage_opensRange,Scheme.Hom.preimage_top]

include h in
theorem chart_ratio {p : A} (hp : p ∈ 𝒜 1) :
    a (dehom 𝒜 hf (ψ p)) = a (dehom 𝒜 hf (ψ g)) * b (dehom 𝒜 hg p) := by
  let t := a.comp (dehom 𝒜 hf)
  have ht : IsUnit (t f) := by dsimp [t]; rw [dehom_self,map_one]; exact isUnit_one
  have hu : IsUnit (t (ψ g)) := chart_unit 𝒜 ψ hψ hf hg a b h
  have ht' := congrArg (· ≫ Proj.map ψ hψ) (evalAway_eq 𝒜 t ht hu hf (ψ.map_mem hg))
  rw [evalAway_dehom,Category.assoc,h,Category.assoc,Proj.awayι_comp_map ψ hψ Nat.one_pos g hg,← Category.assoc,
    cancel_mono,← Spec.map_comp,← CommRingCat.ofHom_comp] at ht'
  have hb : b = (evalAway 𝒜 t hu).comp (Away.map ψ g) :=
    congrArg (fun x => x.hom) (Spec.map_injective ht')
  rw [hb,dehom_of_mem _ hg hp,RingHom.comp_apply,Away.map_mk]
  have hh := evalAway_mk 𝒜 t hu (ψ.map_mem hg) 1 (ψ p) (by simpa using ψ.map_mem hp)
  rw [pow_one] at hh
  exact hh.symm

end

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R]
  (F : Equation (n+1) A) (M : GLN (n+1) A) (hM : Matrix.ProjGenLinGroup.mk M ∈ ProjectiveAut.group F)
  (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : F.Chart j →+* R)
  (h : Spec.map (ofHom s) ≫ chartι F i ≫ morphism F M hM = Spec.map (ofHom t) ≫ chartι F j)

abbrev transformed (k : Fin (n+1)) := F.chart i (linearForm M.val k)

include h in
theorem transformed_unit : IsUnit (s (transformed F M i j)) := by
  rw [chartι,chartι,Category.assoc,← Category.assoc,← Category.assoc _ _ (Proj.awayι _ _ _ _),
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp] at h
  have he := chart_unit _ (pullback F M hM) _ (F.coordinate_degree i) (F.coordinate_degree j) _ _ h
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    Equation.coordinate,pullback_mk,F.chart_equiv_dehom,transform_X,inv_inv] at he
  exact he

include h in
theorem transformed_ratio (k : Fin (n+1)) :
    s (transformed F M i k) = s (transformed F M i j) * t (F.chart j (X k)) := by
  rw [chartι,chartι,Category.assoc,← Category.assoc,← Category.assoc _ _ (Proj.awayι _ _ _ _),
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp] at h
  have he := chart_ratio _ (pullback F M hM) _ (F.coordinate_degree i) (F.coordinate_degree j)
    _ _ h (F.coordinate_degree k)
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    Equation.coordinate,pullback_mk,F.chart_equiv_dehom,transform_X,inv_inv] at he
  exact he

include h in
theorem transformed_constant (a : A) : s (F.chart i (C a)) = t (F.chart j (C a)) := by
  have he := congrArg (· ≫ projection F) h
  rw [Category.assoc,Category.assoc _ (morphism F M hM),morphism_base,chartι_projection,
    Category.assoc _ (chartι F j),chartι_projection,← Spec.map_comp,← Spec.map_comp] at he
  exact DFunLike.congr_fun (congrArg (fun f => f.hom) (Spec.map_injective he)) a

end NcCubic.Paper.SchemeAut
