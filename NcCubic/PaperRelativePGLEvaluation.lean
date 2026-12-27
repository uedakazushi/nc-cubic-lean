/- Pulling a projective class back along a test morphism on which
one specified homogeneous coordinate becomes invertible. -/
module
public import NcCubic.PaperRelativePGLCharts

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Charts
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {S T : Scheme.{0}}

theorem factor (i : T ⟶ S) (x : Γ(S,⊤)) (h : IsUnit (i.appTop x)) :
    ∃ l : T ⟶ (S.basicOpen x).toScheme, l ≫ (S.basicOpen x).ι = i := by
  have hr : Set.range i ⊆ Set.range (S.basicOpen x).ι := by
    rw [Scheme.Opens.range_ι]
    have he := i.preimage_basicOpen_top x
    rw [Scheme.basicOpen_of_isUnit _ h] at he
    rintro _ ⟨t,rfl⟩
    change t ∈ i ⁻¹ᵁ S.basicOpen x
    rw [he]
    trivial
  exact ⟨IsOpenImmersion.lift _ _ hr,IsOpenImmersion.lift_fac _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
theorem localize (i : T ⟶ S) (x : Γ(S,⊤)) (h : IsUnit (i.appTop x))
    (l : T ⟶ (S.basicOpen x).toScheme) (hl : l ≫ (S.basicOpen x).ι = i) :
    l ≫ (S.isoOfEq (S.toSpecΓ_preimage_basicOpen x)).inv ≫ S.toSpecΓ ∣_ _ ≫
      (basicOpenIsoSpecAway x).hom =
        T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Localization.awayLift i.appTop.hom x h)) := by
  let a := CommRingCat.ofHom (algebraMap Γ(S,⊤) (Localization.Away x))
  have he : a ≫ CommRingCat.ofHom (Localization.awayLift i.appTop.hom x h) = i.appTop := by
    ext t
    simp [a,Localization.awayLift,IsLocalization.Away.lift]
  rw [← cancel_mono (Spec.map a)]
  simp only [Category.assoc]
  conv_rhs => rw [← Spec.map_comp,he,← Scheme.toSpecΓ_naturality]
  unfold a
  rw [basicOpenIsoSpecAway_hom_SpecMap,morphismRestrict_ι,Scheme.isoOfEq_inv_ι_assoc,
    ← Category.assoc,hl]

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} (hs : s ∈ 𝒜 1)

set_option backward.isDefEq.respectTransparency false in
theorem evaluate (f : A →+* Γ(S,⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (i : T ⟶ S) (hu : IsUnit (i.appTop (f s))) :
    i ≫ Proj.fromOfGlobalSections 𝒜 f hf =
      T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (atUnit 𝒜 (i.appTop.hom.comp f) hu)) ≫
        Proj.awayι 𝒜 s hs Nat.one_pos := by
  obtain ⟨l,hl⟩ := factor i _ hu
  have he := Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf Nat.one_pos hs
  refine (congrArg (· ≫ Proj.fromOfGlobalSections 𝒜 f hf) hl.symm).trans ?_
  rw [Category.assoc,← Scheme.Hom.resLE_comp_ι _ he.ge,
    Proj.fromOfGlobalSections_resLE 𝒜 f hf Nat.one_pos hs]
  simp only [Proj.toBasicOpenOfGlobalSections,Category.assoc,Proj.basicOpenIsoSpec_inv_ι]
  rw [← atUnit_comp 𝒜 f i.appTop.hom hu]
  simp only [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rw [← Category.assoc T.toSpecΓ,← localize i (f s) hu l hl]
  simp only [Category.assoc]
  rfl

end NcCubic.Paper.RelativePGL.Charts
