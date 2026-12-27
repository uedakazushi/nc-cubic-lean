/- Recover a morphism of schemes from the coordinate ratios on a test
ring. Both the equation and the target chart may differ from the source. -/
module
public import NcCubic.PolarMovingBase
public import NcCubic.PaperRelativePGLChangeChart
public import NcCubic.PaperFamilyReadout

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over projection chartι chartι_projection transformed
  evalAway evalAway_eq evalAway_dehom)
open RelativePGL
open CommRingCat (ofHom)
open DegreeOneChart (dehom dehom_self)
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

section
variable {A σ R : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
  {B τ : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (ℬ : ℕ → τ) [GradedRing ℬ] {f : A} {g : B} [CommRing R]
  (ψ : ℬ →+*ᵍ 𝒜)
  (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map ψ)
  (hf : f ∈ 𝒜 1) (hg : g ∈ ℬ 1) (a : Away 𝒜 f →+* R)

theorem chart_exists (hu : IsUnit (a (dehom 𝒜 hf (ψ g)))) :
    ∃ b : Away ℬ g →+* R,
      Spec.map (ofHom a) ≫ Proj.awayι 𝒜 f hf Nat.one_pos ≫ Proj.map ψ hψ =
        Spec.map (ofHom b) ≫ Proj.awayι ℬ g hg Nat.one_pos := by
  let t := a.comp (dehom 𝒜 hf)
  have ht : IsUnit (t f) := by dsimp [t]; rw [dehom_self,map_one]; exact isUnit_one
  have hh : IsUnit (t (ψ g)) := hu
  refine ⟨(evalAway 𝒜 t hh).comp (Away.map ψ g),?_⟩
  have he := congrArg (· ≫ Proj.map ψ hψ) (evalAway_eq 𝒜 t ht hh hf (ψ.map_mem hg))
  rw [evalAway_dehom,Category.assoc,Category.assoc,Proj.awayι_comp_map ψ hψ Nat.one_pos g hg] at he
  rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  exact he

end

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R]
  (F G : Equation (n+1) A) (M : GLN (n+1) A)
  (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : G.Chart j →+* R)
  (hc : ∀ a : A, s (F.chart i (C a)) = t (G.chart j (C a)))
  (hr : ∀ k, s (transformed F M i k) = s (transformed F M i j) * t (G.chart j (X k)))

include hc hr in
theorem ratio_homogeneous {p : Form (n+1) A} {d : ℕ} (hp : p.IsHomogeneous d) :
    s (F.chart i (transform M⁻¹ p)) = s (transformed F M i j)^d * t (G.chart j p) := by
  have he : (s.comp (F.chart i)).comp (transform M⁻¹).toRingHom =
      dilate (t.comp (G.chart j)) (s (transformed F M i j)) := by
    ext
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,transform_C,
        dilate,eval₂Hom_C]
      exact hc _
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,transform_X,
        inv_inv,dilate,eval₂Hom_X']
      exact hr _
  exact (DFunLike.congr_fun he p).trans (dilate_homogeneous _ _ hp)

include hc hr in
theorem ratio_equation : s (F.chart i (transform M⁻¹ G.form)) = 0 := by
  rw [ratio_homogeneous F G M i j s t hc hr G.homogeneous,G.chart_form,map_zero,mul_zero]

include hc hr in
theorem ratio_unit : IsUnit (s (transformed F M i j)) := by
  have h := ratio_homogeneous F G M i j s t hc hr
    (transform_homogeneous (isHomogeneous_X A i) M)
  rw [← AlgHom.comp_apply,← transform_mul,inv_mul_cancel,transform_one,
    AlgHom.id_apply,F.chart_self,map_one,pow_one] at h
  exact isUnit_iff_exists_inv.mpr ⟨_,h.symm⟩

section
variable (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)

theorem map_to_chart (hu : IsUnit (s (transformed F g.1 i j))) :
    ∃ w : G.Chart j →+* R,
      Spec.map (ofHom s) ≫ chartι F i ≫ LinearChange.map F G g hg =
        Spec.map (ofHom w) ≫ chartι G j := by
  let a := s.comp (F.chart_equiv i).toRingHom
  let ψ := LinearChange.pull F G g hg
  have hψ := Proj.irrelevant_le_map_of_surjective ψ (LinearChange.pull_surjective F G g hg)
  have hv : IsUnit (a (dehom _ (F.coordinate_degree i) (ψ (G.coordinate j)))) := by
    simp only [a,ψ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
      Equation.coordinate,LinearChange.pull_mk,F.chart_equiv_dehom,transform_X,inv_inv]
    exact hu
  obtain ⟨b,hb⟩ := chart_exists _ _ ψ hψ (F.coordinate_degree i) (G.coordinate_degree j) a hv
  let w := b.comp (G.chart_equiv j).symm.toRingHom
  have hw : w.comp (G.chart_equiv j).toRingHom = b := by
    apply RingHom.ext
    intro x
    exact congrArg b ((G.chart_equiv j).symm_apply_apply x)
  refine ⟨w,?_⟩
  rw [chartι,chartι,Category.assoc,← Category.assoc,← Category.assoc _ _ (Proj.awayι _ _ _ _),
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,hw]
  exact hb

end

theorem chart_ext (u : G.Chart j →+* R)
    (hC : ∀ a : A, u (G.chart j (C a)) = t (G.chart j (C a)))
    (hX : ∀ k, u (G.chart j (X k)) = t (G.chart j (X k))) : u = t := by
  have he : u.comp (G.chart j) = t.comp (G.chart j) := by
    ext
    · exact hC _
    · exact hX _
  exact RingHom.ext fun x => by
    obtain ⟨p,rfl⟩ := G.chart_surjective j x
    exact DFunLike.congr_fun he p

variable (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)

theorem map_chart (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : G.Chart j →+* R)
    (hc : ∀ a : A, s (F.chart i (C a)) = t (G.chart j (C a)))
    (hr : ∀ k, s (transformed F g.1 i k) = s (transformed F g.1 i j) * t (G.chart j (X k))) :
    Spec.map (ofHom s) ≫ chartι F i ≫ LinearChange.map F G g hg =
      Spec.map (ofHom t) ≫ chartι G j := by
  have hu := ratio_unit F G g.1 i j s t hc hr
  obtain ⟨u,he⟩ := map_to_chart F G i j s g hg hu
  have hut : u = t := by
    apply chart_ext G j t
    · intro a
      exact (LinearChange.transformed_constant F G g hg i j s u he a).symm.trans (hc a)
    · intro k
      apply hu.mul_left_cancel
      exact (LinearChange.transformed_ratio F G g hg i j s u he k).symm.trans (hr k)
  rw [← hut]
  exact he

theorem chart_constant (φ : over F ≅ over G)
    (h : Spec.map (ofHom s) ≫ chartι F i ≫ φ.hom.left = Spec.map (ofHom t) ≫ chartι G j)
    (a : A) : s (F.chart i (C a)) = t (G.chart j (C a)) := by
  have he := congrArg (· ≫ projection G) h
  have hb : φ.hom.left ≫ projection G = projection F := Over.w φ.hom
  rw [Category.assoc,Category.assoc _ φ.hom.left,hb,chartι_projection,
    Category.assoc _ (chartι G j),chartι_projection,← Spec.map_comp,← Spec.map_comp] at he
  exact DFunLike.congr_fun (congrArg (fun f => f.hom) (Spec.map_injective he)) a

/-- A matrix sending the first cubic to the second in the scheme-theoretic
sense automatically sends the defining polynomial to a unit multiple. -/
theorem exists_scale (h : F.form ∣ transform M⁻¹ G.form) :
    ∃ u : Aˣ, Change.cubic (M,u) F.form = G.form := by
  obtain ⟨p,hp⟩ := h
  have hd : p.IsHomogeneous 0 := by
    apply F.degree_of_mul (Nat.succ_pos n)
    rw [← hp]
    exact transform_homogeneous G.homogeneous _
  let u := p.coeff 0
  have hc : p = C u := by rw [← homogeneousComponent_zero,homogeneousComponent_eq_self hd]
  rw [hc,mul_comm] at hp
  have hg : G.form = C u * transform M F.form := by
    have he := congrArg (transform M) hp
    rw [← AlgHom.comp_apply,← transform_mul,mul_inv_cancel,transform_one,AlgHom.id_apply,
      map_mul,transform_C] at he
    exact he
  have hu : IsUnit u := by
    rw [← Ideal.span_singleton_eq_top,← top_le_iff,← G.coefficients_span (Nat.succ_pos n)]
    apply Ideal.span_le.mpr
    rintro _ ⟨d,rfl⟩
    rw [coefficients,hg,coeff_C_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  exact ⟨hu.unit,hg.symm⟩

theorem scale_unique {u v : Aˣ} (hu : Change.cubic (M,u) F.form = G.form)
    (hv : Change.cubic (M,v) F.form = G.form) : u = v := by
  apply Units.ext
  apply (F.change M).form_injective (Nat.succ_pos n)
  simpa only [Equation.change,smul_eq_C_mul,Change.cubic] using hu.trans hv.symm

end NcCubic.Paper.Moving
