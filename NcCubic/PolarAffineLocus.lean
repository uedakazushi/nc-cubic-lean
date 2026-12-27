/- An isomorphism inducing the identity on the closed fibre carries a
principal neighbourhood of that fibre into the corresponding target chart. -/
module
public import NcCubic.PolarAffineAux

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open IsLocalRing (closedPoint maximalIdeal)

variable [IsLocalRing A]

theorem covers_closedPoint (e : A →+* B) (he : RingHom.ker e = maximalIdeal A) :
    ∃ y : PrimeSpectrum B, PrimeSpectrum.comap e y = closedPoint A := by
  have hne : (1 : B) ≠ 0 := by
    intro h
    have hu : 1 ∈ RingHom.ker e := by rw [RingHom.mem_ker,map_one,h]
    rw [he] at hu
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr hu)
  let : Nontrivial B := ⟨1,0,hne⟩
  obtain ⟨y⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial B)
  refine ⟨y,PrimeSpectrum.ext (Ideal.IsMaximal.eq_of_le
    (IsLocalRing.maximalIdeal.isMaximal A) (PrimeSpectrum.comap e y).isPrime.ne_top ?_).symm⟩
  rw [← he]
  intro a ha
  change e a ∈ y.asIdeal
  rw [RingHom.mem_ker.mp ha]
  exact y.asIdeal.zero_mem

variable (F G : Equation (n+1) A) (F₀ : Equation (n+1) B) (e : A →+* B)
  (hF : F₀.form = map e F.form) (hG : F₀.form = map e G.form)
  (he : RingHom.ker e = maximalIdeal A) (φ : over F ≅ over G)
  (hφ : change F G F₀ F₀ e hF hG φ = Iso.refl (over F₀))

theorem chart_over_closedPoint (i : Fin (n+1)) (x : PrimeSpectrum (F.Chart i)) :
    (maximalIdeal A).map ((F.chart i).comp C) ≤ x.asIdeal ↔
      (projection F) (chartι F i x) = closedPoint A := by
  rw [← Scheme.Hom.comp_apply,chartι_projection]
  change (maximalIdeal A).map (algebraMap A (F.Chart i)) ≤ x.asIdeal ↔
    PrimeSpectrum.comap (algebraMap A (F.Chart i)) x = closedPoint A
  rw [Ideal.map_le_iff_le_comap,PrimeSpectrum.ext_iff,PrimeSpectrum.comap_asIdeal]
  exact ⟨fun h => ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
    (PrimeSpectrum.comap _ x).isPrime.ne_top h).symm,fun h => le_of_eq h.symm⟩

include he hφ in
theorem compatible_chart (i : Fin (n+1)) (x : PrimeSpectrum (F.Chart i))
    (hx : (maximalIdeal A).map ((F.chart i).comp C) ≤ x.asIdeal) :
    (chartι F i ≫ φ.hom.left) x ∈ Set.range (chartι G i) := by
  obtain ⟨y,hy⟩ := covers_closedPoint e he
  have hk := (chart_over_closedPoint F i x).mp hx
  rw [← Scheme.Hom.comp_apply,chartι_projection] at hk
  obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_SpecMap_of_isPushout _ _ _ _ (SchemeAut.chartPushout F F₀ e hF i)).flip
      x y (hk.trans hy.symm)
  have ht := change_transport F G F₀ F₀ e hF hG φ
  rw [hφ] at ht
  change 𝟙 F₀.hypersurface ≫ _ = _ at ht
  rw [Category.id_comp] at ht
  have h := congrArg (chartι F₀ i ≫ ·) ht
  rw [chartι_transport,← Category.assoc (chartι F₀ i),chartι_transport,
    Category.assoc] at h
  refine ⟨Spec.map (ofHom (onChart G F₀ e hG i)) z,?_⟩
  rw [← hz,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,h]
  rfl

include he hφ in
theorem exists_patch (i : Fin (n+1)) :
    ∃ b : F.Chart i, b - 1 ∈ (maximalIdeal A).map ((F.chart i).comp C) ∧
      Set.range (patch F i b ≫ φ.hom.left) ⊆ Set.range (chartι G i) := by
  let U := (chartι F i ≫ φ.hom.left) ⁻¹ᵁ (chartι G i).opensRange
  obtain ⟨b,hb,hr⟩ := principal_neighbourhood ((maximalIdeal A).map ((F.chart i).comp C)) U
    (compatible_chart F G F₀ e hF hG he φ hφ i)
  refine ⟨b,hb,?_⟩
  rintro _ ⟨x,rfl⟩
  apply hr (PrimeSpectrum.comap (loc b) x)
  rw [← PrimeSpectrum.mem_basicOpen]
  change _ ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum (F.Chart i)))
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away b)]
  exact ⟨x,rfl⟩

end NcCubic.Paper.Moving
