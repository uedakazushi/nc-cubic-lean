/- Extension of the chart comparison in PaperAutChangeChart to a change
between different graded rings and different hypersurfaces. -/
module
public import NcCubic.PaperRelativePGLChange
public import NcCubic.PaperAutChangeChart

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.LinearChange
open AlgebraicGeometry CategoryTheory MvPolynomial Family
open SchemeAut (chartι projection transformed chartι_projection
  evalAway evalAway_eq evalAway_dehom evalAway_mk)
open CommRingCat (ofHom)
open DegreeOneChart (dehom dehom_of_mem dehom_self)
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

section
variable {A σ R : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
  {B τ : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (ℬ : ℕ → τ) [GradedRing ℬ] {f : A} {g : B} [CommRing R]
  (ψ : ℬ →+*ᵍ 𝒜)
  (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map ψ)
  (hf : f ∈ 𝒜 1) (hg : g ∈ ℬ 1) (a : Away 𝒜 f →+* R) (b : Away ℬ g →+* R)
  (h : Spec.map (ofHom a) ≫ Proj.awayι 𝒜 f hf Nat.one_pos ≫ Proj.map ψ hψ =
      Spec.map (ofHom b) ≫ Proj.awayι ℬ g hg Nat.one_pos)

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
    Proj.basicOpen ℬ g = ⊤
  rw [h,← Proj.opensRange_awayι ℬ g hg Nat.one_pos]
  change Spec.map (ofHom b) ⁻¹ᵁ
    (Proj.awayι ℬ g hg Nat.one_pos ⁻¹ᵁ (Proj.awayι ℬ g hg Nat.one_pos).opensRange) = ⊤
  rw [Scheme.Hom.preimage_opensRange,Scheme.Hom.preimage_top]

include h in
theorem chart_ratio {p : B} (hp : p ∈ ℬ 1) :
    a (dehom 𝒜 hf (ψ p)) = a (dehom 𝒜 hf (ψ g)) * b (dehom ℬ hg p) := by
  let t := a.comp (dehom 𝒜 hf)
  have ht : IsUnit (t f) := by dsimp [t]; rw [dehom_self,_root_.map_one]; exact isUnit_one
  have hu : IsUnit (t (ψ g)) := chart_unit 𝒜 ℬ ψ hψ hf hg a b h
  have ht' := congrArg (· ≫ Proj.map ψ hψ) (evalAway_eq 𝒜 t ht hu hf (ψ.map_mem hg))
  rw [evalAway_dehom,Category.assoc,h,Category.assoc,Proj.awayι_comp_map ψ hψ Nat.one_pos g hg,
    ← Category.assoc,
    cancel_mono,← Spec.map_comp,← CommRingCat.ofHom_comp] at ht'
  have hb : b = (evalAway 𝒜 t hu).comp (Away.map ψ g) :=
    congrArg (fun x => x.hom) (Spec.map_injective ht')
  rw [hb,dehom_of_mem _ hg hp,RingHom.comp_apply,Away.map_mk]
  have hh := evalAway_mk 𝒜 t hu (ψ.map_mem hg) 1 (ψ p) (by simpa using ψ.map_mem hp)
  rw [pow_one] at hh
  exact hh.symm

end

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R]
  (F G : Equation (n+1) A) (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)
  (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : G.Chart j →+* R)
  (h : Spec.map (ofHom s) ≫ chartι F i ≫ map F G g hg = Spec.map (ofHom t) ≫ chartι G j)


include h in
theorem transformed_unit : IsUnit (s (transformed F g.1 i j)) := by
  rw [chartι,chartι,Category.assoc,← Category.assoc,← Category.assoc _ _ (Proj.awayι _ _ _ _),
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp] at h
  have he := chart_unit _ _ (pull F G g hg) _ (F.coordinate_degree i) (G.coordinate_degree j) _ _ h
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    Equation.coordinate,pull_mk,F.chart_equiv_dehom,transform_X,inv_inv] at he
  exact he

include h in
theorem transformed_ratio (k : Fin (n+1)) :
    s (transformed F g.1 i k) = s (transformed F g.1 i j) * t (G.chart j (X k)) := by
  rw [chartι,chartι,Category.assoc,← Category.assoc,← Category.assoc _ _ (Proj.awayι _ _ _ _),
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp] at h
  have he := chart_ratio _ _ (pull F G g hg) _ (F.coordinate_degree i) (G.coordinate_degree j)
    _ _ h (G.coordinate_degree k)
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    Equation.coordinate,pull_mk,F.chart_equiv_dehom,G.chart_equiv_dehom,transform_X,inv_inv] at he
  exact he

include h in
theorem transformed_constant (a : A) : s (F.chart i (C a)) = t (G.chart j (C a)) := by
  have he := congrArg (· ≫ projection G) h
  rw [Category.assoc,Category.assoc _ (map F G g hg),map_base,chartι_projection,
    Category.assoc _ (chartι G j),chartι_projection,← Spec.map_comp,← Spec.map_comp] at he
  exact DFunLike.congr_fun (congrArg (fun f => f.hom) (Spec.map_injective he)) a

end NcCubic.Paper.RelativePGL.LinearChange
