/- A projective class built from sections is natural for arbitrary
pullbacks. Verification on the homogeneous coordinate opens suffices. -/
module
public import NcCubic.PaperRelativePGLEvaluation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Charts
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {S T Y : Scheme.{0}} {ι : Type}

theorem unit_of_mem (i : T ⟶ S) {x : Γ(S,⊤)}
    (h : Set.range i ⊆ S.basicOpen x) : IsUnit (i.appTop x) := by
  apply T.toRingedSpace.isUnit_of_isUnit_germ
  intro t ht
  have he : t ∈ i ⁻¹ᵁ S.basicOpen x := h ⟨t,rfl⟩
  rw [i.preimage_basicOpen_top] at he
  exact (T.mem_basicOpen _ _ ht).mp he

theorem restrict_unit (x : Γ(S,⊤)) : IsUnit ((S.basicOpen x).ι.appTop x) :=
  unit_of_mem _ (by rw [Scheme.Opens.range_ι])

theorem cover (x : ι → Γ(S,⊤)) (hx : Ideal.span (Set.range x) = ⊤) :
    ⨆ i, S.basicOpen (x i) = ⊤ := by
  ext1
  apply compl_injective
  simp only [TopologicalSpace.Opens.coe_iSup,Set.compl_iUnion,← Scheme.zeroLocus_singleton,
    ← Scheme.zeroLocus_iUnion,Set.iUnion_singleton_eq_range,TopologicalSpace.Opens.coe_top,
    Set.compl_univ]
  rw [← Scheme.zeroLocus_span,hx]
  simp

theorem ext (x : ι → Γ(S,⊤)) (hx : Ideal.span (Set.range x) = ⊤) (f g : S ⟶ Y)
    (h : ∀ (T : Scheme.{0}) (i : T ⟶ S) (j : ι), IsUnit (i.appTop (x j)) → i ≫ f = i ≫ g) :
    f = g := by
  apply (S.openCoverOfIsOpenCover (fun j => S.basicOpen (x j)) (cover x hx)).hom_ext
  intro j
  exact h _ _ j (restrict_unit (x j))

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem irrelevant (x : ι → A) (hx : ∀ j, x j ∈ 𝒜 1)
    (f : A →+* Γ(S,⊤)) (hf : Ideal.span (Set.range (f ∘ x)) = ⊤) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤ := by
  rw [← top_le_iff,← hf]
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Ideal.mem_map_of_mem
  simp [-ZeroMemClass.coe_eq_zero,DirectSum.decompose_of_mem_ne 𝒜 (hx j) Nat.one_ne_zero]

theorem span_post (x : ι → A) (f : A →+* Γ(S,⊤)) (hf : Ideal.span (Set.range (f ∘ x)) = ⊤)
    (i : T ⟶ S) :
    Ideal.span (Set.range ((i.appTop.hom.comp f) ∘ x)) = ⊤ := by
  change Ideal.span (Set.range (i.appTop.hom ∘ (f ∘ x))) = ⊤
  rw [Set.range_comp,← Ideal.map_span,hf,Ideal.map_top]

theorem natural (x : ι → A) (hx : ∀ j, x j ∈ 𝒜 1)
    (f : A →+* Γ(S,⊤)) (hf : Ideal.span (Set.range (f ∘ x)) = ⊤)
    (i : T ⟶ S) :
    i ≫ Proj.fromOfGlobalSections 𝒜 f (irrelevant 𝒜 x hx f hf) =
      Proj.fromOfGlobalSections 𝒜 (i.appTop.hom.comp f)
        (irrelevant 𝒜 x hx _ (span_post x f hf i)) := by
  apply ext _ (span_post x f hf i)
  intro U u j h
  have hu : IsUnit ((u ≫ i).appTop (f (x j))) := h
  rw [← Category.assoc,evaluate 𝒜 (hx j) _ _ _ hu,evaluate 𝒜 (hx j) _ _ _ h]
  rfl

end NcCubic.Paper.RelativePGL.Charts
