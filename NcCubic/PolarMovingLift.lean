/- Lifting tests of the graph of a relative isomorphism along a
coefficient morphism with specified value on the chosen test ring. -/
module
public import NcCubic.PolarMovingPush

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over chartι chartPushout chartι_projection transportPullback projection)
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    (F G : Equation (n+1) A) (e : A →+* B) (φ : over F ≅ over G)

theorem lift_chart (i : Fin (n+1)) (s : F.Chart i →+* R) (k : B →+* R)
    (h : k.comp e = s.comp (algebraMap A (F.Chart i))) :
    ∃ u : (F.base e).Chart i →+* R, u.comp (F.baseChart e i) = s ∧
      u.comp (algebraMap B ((F.base e).Chart i)) = k := by
  have hP := chartPushout F (F.base e) e rfl i
  have he : ofHom e ≫ ofHom k = ofHom (algebraMap A (F.Chart i)) ≫ ofHom s :=
    CommRingCat.hom_ext h
  exact ⟨(hP.desc _ _ he).hom,congrArg (fun f => f.hom) (hP.inr_desc _ _ he),
    congrArg (fun f => f.hom) (hP.inl_desc _ _ he)⟩

theorem lift_graph (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : G.Chart j →+* R)
    (u : (F.base e).Chart i →+* R) (v : (G.base e).Chart j →+* R)
    (hs : u.comp (F.baseChart e i) = s) (ht : v.comp (G.baseChart e j) = t)
    (hc : u.comp (algebraMap B ((F.base e).Chart i)) =
      v.comp (algebraMap B ((G.base e).Chart j)))
    (h : Spec.map (ofHom s) ≫ chartι F i ≫ φ.hom.left = Spec.map (ofHom t) ≫ chartι G j) :
    Spec.map (ofHom u) ≫ chartι (F.base e) i ≫ (baseIso F G e φ).hom.left =
      Spec.map (ofHom v) ≫ chartι (G.base e) j := by
  apply (transportPullback G (G.base e) e rfl).hom_ext
  · rw [Category.assoc,Category.assoc (chartι (F.base e) i),baseIso,change_transport,
      ← Category.assoc (chartι (F.base e) i),chart_base,
      Category.assoc (Spec.map (ofHom v)),chart_base]
    rw [← hs,← ht,CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
      Category.assoc,← Category.assoc (Spec.map (ofHom (F.baseChart e i))),
      Category.assoc (Spec.map (ofHom v))] at h
    exact h
  · have hp : (baseIso F G e φ).hom.left ≫ projection (G.base e) = projection (F.base e) :=
      Over.w _
    rw [Category.assoc,Category.assoc (chartι (F.base e) i),hp,chartι_projection,
      Category.assoc (Spec.map (ofHom v)),chartι_projection,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hc)

theorem restrict_graph {T : Type} [CommRing T] (i j : Fin (n+1))
    (s : F.Chart i →+* R) (t : G.Chart j →+* R)
    (h : Spec.map (ofHom s) ≫ chartι F i ≫ φ.hom.left = Spec.map (ofHom t) ≫ chartι G j)
    (f : R →+* T) :
    Spec.map (ofHom (f.comp s)) ≫ chartι F i ≫ φ.hom.left =
      Spec.map (ofHom (f.comp t)) ≫ chartι G j := by
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc (Spec.map (ofHom f)) (Spec.map (ofHom t)),h]

end NcCubic.Paper.Moving
