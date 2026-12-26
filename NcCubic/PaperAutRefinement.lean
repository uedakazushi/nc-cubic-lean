/- Detecting equality of regular functions on arbitrary affine
refinements of the graph of an automorphism. -/
module
public import NcCubic.PaperAutTransport
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem local_eq {A : Type} [CommRing A] (a b : A)
    (h : ∀ x : Spec (CommRingCat.of A), ∃ (R : CommRingCat) (t : A →+* R),
      IsOpenImmersion (Spec.map (ofHom t)) ∧ x ∈ Set.range (Spec.map (ofHom t)) ∧ t a = t b) :
    a = b := by
  choose R t hopen hmem he using h
  let Y := Spec (CommRingCat.of A)
  let U : Y.AffineOpenCover := {
    I₀ := Y
    X := R
    f := fun x => Spec.map (ofHom (t x))
    idx := id
    covers := hmem }
  have hq : Spec.map (ofHom (Polynomial.evalRingHom a)) =
      Spec.map (ofHom (Polynomial.evalRingHom b)) := by
    apply U.openCover.hom_ext
    intro x
    change Spec.map (ofHom (t x)) ≫ _ = Spec.map (ofHom (t x)) ≫ _
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    change (t x).comp (Polynomial.evalRingHom a) = (t x).comp (Polynomial.evalRingHom b)
    ext <;> simp [he x]
  have h' := congrArg (fun u => u.hom Polynomial.X) (Spec.map_injective hq)
  change Polynomial.eval a Polynomial.X = Polynomial.eval b Polynomial.X at h'
  simpa only [Polynomial.eval_X] using h'

variable {n : ℕ} {A : Type} [CommRing A] (F : Equation (n+1) A)

theorem graph_eq (φ : Aut (over F)) (j : Fin (n+1)) (a b : F.Chart j)
    (h : ∀ (i : Fin (n+1)) {R : Type} [CommRing R] (s : F.Chart i →+* R) (t : F.Chart j →+* R),
      s.Etale → Spec.map (ofHom s) ≫ chartι F i ≫ arrow F φ = Spec.map (ofHom t) ≫ chartι F j →
      t a = t b) : a = b := by
  apply local_eq
  intro x
  let f := chartι F j ≫ arrow F φ⁻¹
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
    rw [Category.assoc,Category.assoc,← arrow_mul,mul_inv_cancel,arrow_one,Category.comp_id]

end NcCubic.Paper.SchemeAut
