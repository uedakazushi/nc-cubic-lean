/- A projective chart with one homogeneous coordinate equal to 1
represents normalized lifts, on all test schemes. -/
module
public import NcCubic.PaperRelativePGLEvaluation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Charts
open AlgebraicGeometry CategoryTheory HomogeneousLocalization DegreeOneChart
variable {S : Scheme.{0}} {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} (hs : s ∈ 𝒜 1)

theorem formula (f : A →+* Γ(S,⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (h : f s = 1) (w : Away 𝒜 s →+* Γ(S,⊤)) (hw : ∀ p, w (dehom 𝒜 hs p) = f p) :
    Proj.fromOfGlobalSections 𝒜 f hf =
      S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom w) ≫ Proj.awayι 𝒜 s hs Nat.one_pos := by
  have hu : IsUnit (Scheme.Hom.appTop (𝟙 S) (f s)) := by rw [h]; exact isUnit_one
  have he := evaluate 𝒜 hs f hf (𝟙 S) hu
  rw [Category.id_comp] at he
  refine he.trans ?_
  have ha : atUnit 𝒜 f (h.symm ▸ isUnit_one) = w := by
    apply RingHom.ext
    intro t
    obtain ⟨p,rfl⟩ := dehom_surjective 𝒜 hs t
    exact (atUnit_one 𝒜 hs f h p).trans (hw p).symm
  rw [← ha]
  rfl

theorem normalized (f : A →+* Γ(S,⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (h : f s = 1) :
    Proj.fromOfGlobalSections 𝒜 f hf =
      S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (atUnit 𝒜 f (h.symm ▸ isUnit_one))) ≫
        Proj.awayι 𝒜 s hs Nat.one_pos :=
  formula 𝒜 hs f hf h _ (atUnit_one 𝒜 hs f h)

include hs in
theorem normalized_unique [IsAffine S] (f g : A →+* Γ(S,⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (hg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map g = ⊤) (h : f s = 1) (k : g s = 1)
    (he : Proj.fromOfGlobalSections 𝒜 f hf = Proj.fromOfGlobalSections 𝒜 g hg) : f = g := by
  rw [normalized 𝒜 hs _ _ h,normalized 𝒜 hs _ _ k,← Category.assoc,
    ← Category.assoc, cancel_mono] at he
  have hm := Spec.map_injective ((cancel_epi S.toSpecΓ).mp he)
  have hp : atUnit 𝒜 f (h.symm ▸ isUnit_one) = atUnit 𝒜 g (k.symm ▸ isUnit_one) :=
    congrArg (fun r => r.hom) hm
  apply RingHom.ext
  intro p
  rw [← atUnit_one 𝒜 hs f h p,← atUnit_one 𝒜 hs g k p,hp]

end NcCubic.Paper.RelativePGL.Charts
