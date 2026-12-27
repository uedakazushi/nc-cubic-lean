/- Uniqueness of pushforward along a relative isomorphism. As in
PaperAutRefinement, each point has an affine neighbourhood mapping to
a source chart and a target chart. -/
module
public import NcCubic.PaperRelativePGLChangePush
public import NcCubic.PaperAutPushUnique

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.LinearChange
open AlgebraicGeometry CategoryTheory Family JacobiEquations
open SchemeAut (over chartι cover local_eq Restriction)
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {n : ℕ} {A : Type} [CommRing A] (F G : Equation (n+1) A)

theorem graph_eq (φ : over F ≅ over G) (j : Fin (n+1)) (a b : G.Chart j)
    (h : ∀ (i : Fin (n+1)) {R : Type} [CommRing R] (s : F.Chart i →+* R) (t : G.Chart j →+* R),
      s.Etale → Spec.map (ofHom s) ≫ chartι F i ≫ φ.hom.left = Spec.map (ofHom t) ≫ chartι G j →
      t a = t b) : a = b := by
  have : IsIso φ.inv.left := ((Over.forget _).mapIso φ.symm).isIso_hom
  apply local_eq
  intro x
  let f := chartι G j ≫ φ.inv.left
  let i := (cover F).idx (f x)
  have hx : x ∈ f ⁻¹ᵁ (chartι F i).opensRange := (cover F).covers (f x)
  obtain ⟨R,g,hg,hxg,h'⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let t := (Spec.preimage g).hom
  have ht : Spec.map (ofHom t) = g := Spec.map_preimage g
  refine ⟨R,t,ht.symm ▸ hg,by rw [ht]; exact hxg,?_⟩
  have hr : Set.range (g ≫ f) ⊆ Set.range (chartι F i) := by
    rintro _ ⟨z,rfl⟩
    exact h' ⟨z,rfl⟩
  let u := IsOpenImmersion.lift (chartι F i) (g ≫ f) hr
  let s := (Spec.preimage u).hom
  have hs : Spec.map (ofHom s) = u := Spec.map_preimage u
  apply h i s t
  · apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := ofHom s)).mp
    rw [hs]
    infer_instance
  · rw [ht,hs,← Category.assoc,show u ≫ chartι F i = g ≫ f from IsOpenImmersion.lift_fac _ _ _]
    dsimp only [f]
    rw [Category.assoc,Category.assoc,← Over.comp_left,φ.inv_hom_id,Over.id_left]
    change g ≫ chartι G j ≫ 𝟙 G.hypersurface = _
    rw [Category.comp_id]

theorem Pushes.unique {F G : Equation (n+1) A} {φ : over F ≅ over G}
    {B : Bivector F} {C D : Bivector G} (h : Pushes F G φ B C) (h' : Pushes F G φ B D) :
    C = D := by
  apply Bivector.ext
  intro j k l
  apply graph_eq F G φ j
  intro i R _ s t hs he
  let := s.toAlgebra
  have : Algebra.Etale (F.Chart i) R := hs
  obtain ⟨E⟩ := Restriction.exists_of_etale (R := R) (B.bracket i)
  exact (h i j s t he E _ _).symm.trans (h' i j s t he E _ _)

variable [Algebra ℂ A] (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)

theorem pushes_iff (hN : 5 ≤ n+1) (P Q : Exterior (n+1) A) :
    Pushes F G (overIso F G g hg) (F.bivector P) (G.bivector Q) ↔ Change.tensor g P = Q :=
  ⟨fun h => (G.bivector_bijective hN).1 ((pushes F G g hg P).unique h),
    fun h => h ▸ pushes F G g hg P⟩

theorem unique_pushforward (hN : 5 ≤ n+1) (B : Bivector F) :
    ∃! D, Pushes F G (overIso F G g hg) B D := by
  obtain ⟨P,rfl⟩ := (F.bivector_bijective hN).2 B
  have h := pushes F G g hg P
  exact ⟨_,h,fun _ e => e.unique h⟩

end NcCubic.Paper.RelativePGL.LinearChange
