/- Projective classes commute with graded projections, and are
unchanged by weighted changes of the generator. -/
module
public import NcCubic.PaperRelativePGLNatural
public import NcCubic.PaperCoverFlat
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Charts
open AlgebraicGeometry CategoryTheory HomogeneousLocalization DegreeOneChart
variable {S T : Scheme.{0}} {ι : Type}
variable {A B D σ τ : Type} [CommRing A] [CommRing B] [CommRing D]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ B] [AddSubgroupClass τ B] (ℬ : ℕ → τ) [GradedRing ℬ]

theorem eval_graded {s : A} (hs : s ∈ 𝒜 1) (φ : 𝒜 →+*ᵍ ℬ)
    (f : B →+* D) (h : IsUnit (f (φ s))) :
    (atUnit ℬ f h).comp (Away.map φ s) = atUnit 𝒜 (f.comp φ.toRingHom) h := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := dehom_surjective _ hs x
  rw [RingHom.comp_apply,CriticalCover.dehom_natural]
  induction p using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | @homogeneous i a =>
    exact (atUnit_homogeneous ℬ (φ.map_mem hs) f h hv (p := φ a) (φ.map_mem a.property)).trans
      (atUnit_homogeneous 𝒜 hs (f.comp φ.toRingHom) h (v := v) hv a.property).symm

theorem project (x : ι → A) (hx : ∀ j, x j ∈ 𝒜 1)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (f : B →+* Γ(S,⊤)) (hf : Ideal.span (Set.range ((f.comp φ.toRingHom) ∘ x)) = ⊤) :
    Proj.fromOfGlobalSections ℬ f (irrelevant ℬ (φ ∘ x) (fun j => φ.map_mem (hx j)) f hf) ≫
      Proj.map φ hφ =
        Proj.fromOfGlobalSections 𝒜 (f.comp φ.toRingHom) (irrelevant 𝒜 x hx _ hf) := by
  apply ext _ hf
  intro T i j hu
  have he : IsUnit (i.appTop (f (φ (x j)))) := hu
  rw [← Category.assoc,evaluate ℬ (φ.map_mem (hx j)) _ _ _ he,
    evaluate 𝒜 (hx j) _ _ _ hu,Category.assoc,Category.assoc]
  have ha := Proj.awayι_comp_map φ hφ Nat.one_pos (x j) (hx j)
  erw [ha]
  rw [← Category.assoc (Spec.map _),← Spec.map_comp,← CommRingCat.ofHom_comp]
  have hb := eval_graded 𝒜 ℬ (hx j) φ (i.appTop.hom.comp f) he
  rw [hb]

theorem equal_local {s : A} (hs : s ∈ 𝒜 1) (f g : A →+* D)
    (u : Dˣ) (h : ∀ n p, p ∈ 𝒜 n → g p = (u:D)^n * f p)
    (hf : IsUnit (f s)) (hg : IsUnit (g s)) : atUnit 𝒜 f hf = atUnit 𝒜 g hg := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hf
  have hw : g s * ((↑u⁻¹ : D) * v) = 1 := by
    rw [h 1 s hs,pow_one,mul_mul_mul_comm,Units.mul_inv,hv,one_mul]
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := dehom_surjective _ hs x
  induction p using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | @homogeneous i a =>
    rw [atUnit_homogeneous _ _ _ _ hv a.property,atUnit_homogeneous _ _ _ _ hw a.property,
      h i a.val a.property,mul_pow,mul_mul_mul_comm,← mul_pow,Units.mul_inv,one_pow,one_mul]

theorem equal (x : ι → A) (hx : ∀ j, x j ∈ 𝒜 1)
    (f g : A →+* Γ(S,⊤)) (hf : Ideal.span (Set.range (f ∘ x)) = ⊤)
    (hg : Ideal.span (Set.range (g ∘ x)) = ⊤)
    (u : Γ(S,⊤)ˣ) (h : ∀ n p, p ∈ 𝒜 n → g p = (u : Γ(S,⊤))^n * f p) :
    Proj.fromOfGlobalSections 𝒜 f (irrelevant 𝒜 x hx f hf) =
      Proj.fromOfGlobalSections 𝒜 g (irrelevant 𝒜 x hx g hg) := by
  apply ext _ hf
  intro T i j hu
  have he : IsUnit (i.appTop (g (x j))) := by
    rw [h 1 _ (hx j),pow_one,map_mul]
    exact (u.isUnit.map i.appTop.hom).mul hu
  rw [evaluate 𝒜 (hx j) _ _ _ hu,evaluate 𝒜 (hx j) _ _ _ he]
  rw [equal_local 𝒜 (hx j) (i.appTop.hom.comp f) (i.appTop.hom.comp g) (Units.map i.appTop.hom.toMonoidHom u) (by
    intro n p hp
    simp only [RingHom.comp_apply,h n p hp,map_mul,map_pow]
    rfl) hu he]

end NcCubic.Paper.RelativePGL.Charts
