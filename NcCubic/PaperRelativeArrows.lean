/- Comparison of the complex fibre of every model of the relative
stack with the groupoid of Poisson cubics. See all_objects for objects
in the category fibred in groupoids and all_maps for maps from Spec ℂ.
The identifications are along arbitrary chosen presentation isomorphisms
and use the same point and inclusion maps as the relative fibre square. -/
module
public import NcCubic.PaperRelativeArrowsAtlas
public import NcCubic.PolarRelativePGLFieldObject
public import NcCubic.PolarRelativePointLift

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack SchemeOrbit
open RelativeFibre.Descent RelativeScheme RelativePGL
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (a : Model (quotientStack s.pair.realization))
    (ha : IsAlgebraicStack.{0,0} C Base s.pair.base a.small)

abbrev PointMap := schemeStack.{0,0} C Base s.pair.base (test s) ⟶ a.algebraic ha

abbrev atPoint (u : PointMap s a ha) :=
  (a.small.p.twoYonedaEvaluation (test s)).obj u.hom.hom

def twoEquiv (u v : PointMap s a ha) :
    (u ⟶ v) ≃ (atPoint s a ha u ⟶ atPoint s a ha v) := by
  have := Functor.twoYonedaEvaluation_isEquivalence a.small.p a.src (test s)
  let E := a.small.p.twoYonedaEvaluation (test s)
  let e : (u ⟶ v) ≃ (u.hom.hom ⟶ v.hom.hom) :=
    ⟨fun r => r.hom.hom,fun r => ⟨⟨r⟩⟩,fun _ => rfl,fun _ => rfl⟩
  exact e.trans (Functor.FullyFaithful.ofFullyFaithful E).homEquiv

theorem two_id (u : PointMap s a ha) : twoEquiv s a ha u u (𝟙 u) = 𝟙 _ :=
  (a.small.p.twoYonedaEvaluation (test s)).map_id u.hom.hom

theorem two_comp {u v w : PointMap s a ha} (f : u ⟶ v) (g : v ⟶ w) :
    twoEquiv s a ha u w (f ≫ g) =
      twoEquiv s a ha u v f ≫ twoEquiv s a ha v w g :=
  (a.small.p.twoYonedaEvaluation (test s)).map_comp f.hom.hom g.hom.hom

theorem representsMap (p : a.small.p.Fiber (test s)) :
    ∃ u : PointMap s a ha, Nonempty (atPoint s a ha u ≅ p) := by
  have := Functor.twoYonedaEvaluation_isEquivalence a.small.p a.src (test s)
  let E := a.small.p.twoYonedaEvaluation (test s)
  exact ⟨Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom
    (E.objPreimage p)),⟨E.objObjPreimageIso p⟩⟩

end NcCubic.Paper.RelativeArrows

/- The presentation is the same as that in the 2-fibre square over
a specified cubic. This holds before passing to isomorphism classes. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack SchemeOrbit Family
open RelativeFibre RelativeFibre.Descent RelativeFibre.Projective RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (a : Model (quotientStack s.pair.realization))
    (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F)

theorem sitePair_specified : sitePair s (bracketFrame F x) = pairPoint s h F x := by
  apply (Space.siteToOver C s.pair.base).map_injective
  change testIso.inv ≫ ((testIso.hom ≫ x) ≫ inclusion F hN) ≫ pairMap hN =
    x ≫ inclusion F hN ≫ pairMap hN
  rw [Category.assoc,Category.assoc,testIso.inv_hom_id_assoc]

theorem term_specified : term s a (bracketFrame F x) = pairObject s h F x a := by
  unfold term
  rw [sitePair_specified s h]

def fixed {p : a.small.p.Fiber h.base.objectSite} (i : pairObject s h F x a ≅ p) :
    Presentation s a (specified F x) p :=
  ⟨bracketFrame F x,frame_specified F x,eqToIso (term_specified s h a F x) ≪≫ i⟩

variable (ha : IsAlgebraicStack.{0,0} C Base s.pair.base a.small)

abbrev specifiedMap : PointMap s a ha := chooseBracket h F x ≫ algebraicInclusion s h F a ha

def fixedMap {u : PointMap s a ha} (i : specifiedMap s h a F x ha ≅ u) :
    Presentation s a (specified F x) (atPoint s a ha u) :=
  fixed s h a F x (eqToIso (inclusion_object s h F x a ha).symm ≪≫
    (a.small.p.twoYonedaEvaluation (test s)).mapIso
      (⟨i.hom.hom.hom,i.inv.hom.hom,congrArg (fun f => f.hom.hom) i.hom_inv_id,
        congrArg (fun f => f.hom.hom) i.inv_hom_id⟩ :
        (specifiedMap s h a F x ha).hom.hom ≅ u.hom.hom))

end NcCubic.Paper.RelativeArrows

/- Maps from the point to the algebraic stack and 2-cells between them. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Family SchemeOrbit
open RelativeFibre.Descent RelativeScheme RelativePGL RelativeIso
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    {s : Supports C hN} {a : Model (quotientStack s.pair.realization)}
    {ha : IsAlgebraicStack.{0,0} C Base s.pair.base a.small}
    {X Y Z : Representative (n+1) ℂ} {u v w : PointMap s a ha} (hn : 5 ≤ n+1)
    (i : Presentation s a X (atPoint s a ha u))
    (j : Presentation s a Y (atPoint s a ha v))
    (k : Presentation s a Z (atPoint s a ha w))

def cells : (u ⟶ v) ≃ {φ // CarriesBivector X Y φ} :=
  (twoEquiv s a ha u v).trans (morphisms hn i j)

theorem cells_iff (f : u ⟶ v) (φ : {φ // CarriesBivector X Y φ}) :
    cells hn i j f = φ ↔ IsArrow X Y φ.val
      (matrix s a (i.iso.hom ≫ twoEquiv s a ha u v f ≫ j.iso.inv)) :=
  morphisms_iff hn i j _ _

theorem cells_id : (cells hn i i (𝟙 u)).val = Iso.refl _ := by
  unfold cells
  rw [Equiv.trans_apply,two_id,morphisms_id]

theorem cells_comp (f : u ⟶ v) (g : v ⟶ w) :
    (cells hn i k (f ≫ g)).val = (cells hn i j f).val ≪≫ (cells hn j k g).val := by
  unfold cells
  rw [Equiv.trans_apply,two_comp]
  exact morphisms_comp hn i j k _ _

theorem cells_inv (f : u ≅ v) :
    (cells hn j i f.inv).val = (cells hn i j f.hom).val.symm := by
  let e : atPoint s a ha u ≅ atPoint s a ha v :=
    ⟨twoEquiv s a ha u v f.hom,twoEquiv s a ha v u f.inv,
      by rw [← two_comp,Iso.hom_inv_id,two_id],by rw [← two_comp,Iso.inv_hom_id,two_id]⟩
  exact morphisms_inv hn i j e

end NcCubic.Paper.RelativeArrows

/- Every object of the complex fibre can be presented by an actual
Poisson cubic. With these representatives chosen for all objects at
once, the Hom bijections preserve identities, composites and inverses.
The same holds for all maps from Spec ℂ and their 2-cells. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack SchemeOrbit Family
open RelativeFibre RelativeFibre.Descent RelativeFibre.Projective RelativePGL
open ProjectiveAut (Poisson)
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (a : Model (quotientStack s.pair.realization))
    (hn : 5 ≤ n+1)

abbrev Isomorphisms {F G : Equation (n+1) ℂ} (x : pt ⟶ Poisson F) (y : pt ⟶ Poisson G) :=
  {φ : LinearAction.over F ≅ LinearAction.over G // LinearChange.Pushes F G φ
    (bracketEquiv F hn x).val (bracketEquiv G hn y).val}

def actual {F G : Equation (n+1) ℂ} (x : pt ⟶ Poisson F) (y : pt ⟶ Poisson G) :
    {φ // RelativeIso.CarriesBivector (specified F x) (specified G y) φ} ≃
      Isomorphisms hn x y :=
  Equiv.subtypeEquivRight fun φ => by
    rw [bracket_specified,bracket_specified]

def objectHoms {p q : a.small.p.Fiber h.base.objectSite}
    {F G : Equation (n+1) ℂ} {x : pt ⟶ Poisson F} {y : pt ⟶ Poisson G}
    (i : pairObject s h F x a ≅ p) (j : pairObject s h G y a ≅ q) :
    (p ⟶ q) ≃ Isomorphisms hn x y :=
  (morphisms hn (fixed s h a F x i) (fixed s h a G y j)).trans (actual hn x y)

/-- A simultaneous, composition-preserving comparison on the whole fibre. -/
theorem all_objects :
    ∃ (F : a.small.p.Fiber h.base.objectSite → Equation (n+1) ℂ)
      (x : ∀ p, pt ⟶ Poisson (F p)) (i : ∀ p, pairObject s h (F p) (x p) a ≅ p)
      (e : ∀ p q, (p ⟶ q) ≃ Isomorphisms hn (x p) (x q)),
      (∀ p q, e p q = objectHoms s h a hn (i p) (i q)) ∧
      (∀ p, (e p p (𝟙 p)).val = Iso.refl _) ∧
      (∀ p q r (f : p ⟶ q) (g : q ⟶ r), (e p r (f ≫ g)).val =
        (e p q f).val ≪≫ (e q r g).val) ∧
      (∀ p q (f : p ≅ q), (e q p f.inv).val = (e p q f.hom).val.symm) := by
  choose F x hi using pairObject_surjective s h a
  let i p := Classical.choice (hi p)
  let b p := fixed s h a (F p) (x p) (i p)
  exact ⟨F,x,i,fun p q => objectHoms s h a hn (i p) (i q),fun _ _ => rfl,
    fun p => morphisms_id hn (b p),fun p q r => morphisms_comp hn (b p) (b q) (b r),
    fun p q => morphisms_inv hn (b p) (b q)⟩

variable (ha : IsAlgebraicStack.{0,0} C Base s.pair.base a.small)

theorem supplied (u : PointMap s a ha) :
    ∃ (F : Equation (n+1) ℂ) (x : pt ⟶ Poisson F),
      Nonempty (specifiedMap s h a F x ha ≅ u) :=
  pairMorphism_surjective s h a ha u

def mapHoms {u v : PointMap s a ha}
    {F G : Equation (n+1) ℂ} {x : pt ⟶ Poisson F} {y : pt ⟶ Poisson G}
    (i : specifiedMap s h a F x ha ≅ u) (j : specifiedMap s h a G y ha ≅ v) :
    (u ⟶ v) ≃ Isomorphisms hn x y :=
  (cells hn (fixedMap s h a F x ha i) (fixedMap s h a G y ha j)).trans (actual hn x y)

/-- The comparison on 1-morphisms from Spec ℂ, using the actual 2-cells. -/
theorem all_maps :
    ∃ (F : PointMap s a ha → Equation (n+1) ℂ)
      (x : ∀ u, pt ⟶ Poisson (F u)) (i : ∀ u, specifiedMap s h a (F u) (x u) ha ≅ u)
      (e : ∀ u v, (u ⟶ v) ≃ Isomorphisms hn (x u) (x v)),
      (∀ u v, e u v = mapHoms s h a hn ha (i u) (i v)) ∧
      (∀ u, (e u u (𝟙 u)).val = Iso.refl _) ∧
      (∀ u v w (f : u ⟶ v) (g : v ⟶ w), (e u w (f ≫ g)).val =
        (e u v f).val ≪≫ (e v w g).val) ∧
      (∀ u v (f : u ≅ v), (e v u f.inv).val = (e u v f.hom).val.symm) := by
  choose F x hi using supplied s h a ha
  let i u := Classical.choice (hi u)
  let b u := fixedMap s h a (F u) (x u) ha (i u)
  exact ⟨F,x,i,fun u v => mapHoms s h a hn ha (i u) (i v),fun _ _ => rfl,
    fun u => cells_id hn (b u),fun u v w => cells_comp hn (b u) (b v) (b w),
    fun u v => cells_inv hn (b u) (b v)⟩

/-- For any choice of presentations, the underlying cubic isomorphism
is the one induced by the PGL arrow of the original stack morphism. -/
theorem objectHoms_realizes {p q : a.small.p.Fiber h.base.objectSite}
    {F G : Equation (n+1) ℂ} {x : pt ⟶ Poisson F} {y : pt ⟶ Poisson G}
    (i : pairObject s h F x a ≅ p) (j : pairObject s h G y a ≅ q) (f : p ⟶ q) :
    RelativeIso.IsArrow (specified F x) (specified G y) (objectHoms s h a hn i j f).val
      (matrix s a ((fixed s h a F x i).iso.hom ≫ f ≫ (fixed s h a G y j).iso.inv)) :=
  (morphisms_iff hn (fixed s h a F x i) (fixed s h a G y j) f
    (morphisms hn (fixed s h a F x i) (fixed s h a G y j) f)).mp rfl

theorem mapHoms_realizes {u v : PointMap s a ha}
    {F G : Equation (n+1) ℂ} {x : pt ⟶ Poisson F} {y : pt ⟶ Poisson G}
    (i : specifiedMap s h a F x ha ≅ u) (j : specifiedMap s h a G y ha ≅ v) (f : u ⟶ v) :
    RelativeIso.IsArrow (specified F x) (specified G y) (mapHoms s h a hn ha i j f).val
      (matrix s a ((fixedMap s h a F x ha i).iso.hom ≫ twoEquiv s a ha u v f ≫
        (fixedMap s h a G y ha j).iso.inv)) :=
  (cells_iff hn (fixedMap s h a F x ha i) (fixedMap s h a G y ha j) f
    (cells hn (fixedMap s h a F x ha i) (fixedMap s h a G y ha j) f)).mp rfl

end NcCubic.Paper.RelativeArrows
