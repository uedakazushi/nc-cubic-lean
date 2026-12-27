/- Complex points of the projective presentation. For any pair of
frames, including frames of different cubics, arrows in the model
correspond to the genuine Poisson isomorphisms. The calculation keeps
track of the projective matrix, so the bijection respects composition. -/
module
public import NcCubic.PaperRelativeArrowsModel
public import NcCubic.PaperRelativeIsoPairs
public import NcCubic.PolarRelativePoint
public import NcCubic.PaperRelativePGLStacks
public import NcCubic.PolarRelativeFibre
public import NcCubic.PaperAutGroupAffine
public import NcCubic.PaperFamilyJacobiScheme

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory SchemeOrbit
open Family (Representative)
open RelativeFibre RelativeScheme RelativePGL RelativeIso
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

def testIso : affine ℂ ≅ pt :=
  Over.isoMk (Iso.refl Base) (by
    refine (Category.id_comp pt.hom).trans ?_
    change 𝟙 Base = Spec.map (𝟙 (CommRingCat.of ℂ))
    exact (Spec.map_id (CommRingCat.of ℂ)).symm)

variable {G U T V : Over Base} [GrpObj G] (a : PointAction G U) (δ : V ≅ T)
  (x y : V ⟶ U)

def transport : {g : T ⟶ G // a.act g (δ.inv ≫ x) = δ.inv ≫ y} ≃
    {g : V ⟶ G // a.act g x = y} where
  toFun g := ⟨δ.hom ≫ g.val,by
    have e := congrArg (δ.hom ≫ ·) g.property
    rwa [a.natural,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc] at e⟩
  invFun g := ⟨δ.inv ≫ g.val,by rw [← a.natural,g.property]⟩
  left_inv g := Subtype.ext (δ.inv_hom_id_assoc g.val)
  right_inv g := Subtype.ext (δ.hom_inv_id_assoc g.val)

variable {n : ℕ}

theorem evaluation_mul (f g : affine ℂ ⟶ object (n+1)) :
    evaluation n (f*g) = evaluation n f * evaluation n g := by
  exact (congrArg (Point.base RelativeIso.base)
    (map_mul (value (n+1) (affine ℂ)) f g)).trans (Point.base_mul _ _ _)

theorem arrow_unique (hN : 5 ≤ n+1) {X Y : Representative (n+1) ℂ}
    {φ ψ : LinearAction.over X.equation ≅ LinearAction.over Y.equation}
    {g : Point (n+1) ℂ} (h : IsArrow X Y φ g) (k : IsArrow X Y ψ g) : φ = ψ := by
  obtain ⟨u,rfl,hu,rfl⟩ := h
  obtain ⟨v,hv,hv',rfl⟩ := k
  exact (change_eq_iff hN u hu v hv').mp hv.symm

end NcCubic.Paper.RelativeArrows

/- Present complex objects by actual equation-and-tensor points, in
every model and without selecting another site for the source point. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack SchemeOrbit
open RelativeFibre RelativeFibre.Descent RelativeScheme RelativePGL RelativeIso
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1} (s : Supports C hN)

abbrev test := Space.schemeSiteObject C s.pair.base (X := pt) s.pair.base
abbrev Frame (n : ℕ) := affine ℂ ⟶ Total (Nat.succ_pos n)
local instance affine_complex : IsAffine (affine ℂ).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))

abbrev sitePair (x : Frame n) : test s ⟶ s.pair.objectSite :=
  Space.schemeSiteMap C s.pair.base (X := pt) (Y := Pairs (n+1)) s.pair.base s.pair.objects
    (testIso.inv ≫ x ≫ pairMap hN)

variable (a : Model (quotientStack s.pair.realization))

abbrev term (x : Frame n) := obj (projectivePairAction hN) s.pair a (sitePair s x)

theorem represented (p : a.small.p.Fiber (test s)) :
    ∃ x : Frame n, Nonempty (term s a x ≅ p) := by
  obtain ⟨v,i⟩ := model_field_objects (K := ℂ) s.pair.realization (Iso.refl _) a p
  have : IsLocalRing (Global (affine ℂ)) := (coord ℂ).toRingEquiv.isLocalRing
  let A := Space.siteToOver C s.pair.base
  obtain ⟨x,hx⟩ := (pairFraming hN).splits.lift (testIso.hom ≫ A.map v)
  have e : sitePair s x = v := by
    apply A.map_injective
    change testIso.inv ≫ x ≫ pairMap hN = _
    rw [hx,testIso.inv_hom_id_assoc]
  exact ⟨x,by unfold term; rw [e]; exact i⟩

def elements (x y : Frame n) : (term s a x ⟶ term s a y) ≃
    {g : affine ℂ ⟶ object (n+1) // (projectivePairAction hN).act g
      (x ≫ pairMap hN) = y ≫ pairMap hN} :=
  (actionEquiv (projectivePairAction hN) s.pair (sitePair s x) (sitePair s y) a).trans
    (transport (projectivePairAction hN) testIso (x ≫ pairMap hN) (y ≫ pairMap hN))

def matrix {x y : Frame n} (r : term s a x ⟶ term s a y) : Point (n+1) ℂ :=
  evaluation n (elements s a x y r).val

theorem matrix_comp {x y z : Frame n}
    (r : term s a x ⟶ term s a y) (t : term s a y ⟶ term s a z) :
    matrix s a (r ≫ t) = matrix s a t * matrix s a r := by
  unfold matrix
  rw [← evaluation_mul]
  apply congrArg (evaluation n)
  change testIso.hom ≫ (actionEquiv (projectivePairAction hN) s.pair
    (sitePair s x) (sitePair s z) a (r ≫ t)).val = _
  rw [action_comp,MonObj.comp_mul]
  rfl

end NcCubic.Paper.RelativeArrows

/- Recover the actual isomorphism of cubics and track its action on
the bivector, including identity, composition, and inverse. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack SchemeOrbit
open RelativeFibre.Descent RelativeScheme RelativePGL RelativeIso
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}

theorem jacobi (x : Frame n) : Family.Jacobi (frame x).equation.form (frame x).tensor := by
  let : IsAffine (affine ℂ).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  exact Family.jacobi_base RelativeIso.base.toRingHom ((readPair (Nat.succ_pos n) x).property)

abbrev PoissonIso (x y : Frame n) := {φ // CarriesBivector (frame x) (frame y) φ}

variable (s : Supports C hN) (a : Model (quotientStack s.pair.realization))

theorem matrix_id (x : Frame n) : matrix s a (𝟙 (term s a x)) = 1 := by
  let r := 𝟙 (term s a x)
  apply mul_left_cancel (a := matrix s a r)
  rw [← matrix_comp,Category.id_comp,mul_one]

variable (hn : 5 ≤ n+1)

def compare (x y : Frame n) : (term s a x ⟶ term s a y) ≃ PoissonIso x y :=
  (elements s a x y).trans (action_bijection hn x y).choose.symm

include hn in
theorem realizes {x y : Frame n} (r : term s a x ⟶ term s a y) :
    IsArrow (frame x) (frame y) (compare s a hn x y r).val (matrix s a r) := by
  have h := (action_bijection hn x y).choose_spec
    ((action_bijection hn x y).choose.symm (elements s a x y r))
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem compare_id (x : Frame n) :
    (compare s a hn x x (𝟙 (term s a x))).val = Iso.refl _ := by
  apply arrow_unique hn (realizes s a hn _)
  rw [matrix_id]
  exact RelativeIso.identity _

theorem compare_comp {x y z : Frame n}
    (r : term s a x ⟶ term s a y) (t : term s a y ⟶ term s a z) :
    (compare s a hn x z (r ≫ t)).val =
      (compare s a hn x y r).val ≪≫ (compare s a hn y z t).val := by
  apply arrow_unique hn (realizes s a hn _)
  rw [matrix_comp]
  exact RelativeIso.compose _ _ (realizes s a hn r) (realizes s a hn t)

theorem compare_inv {x y : Frame n} (r : term s a x ≅ term s a y) :
    (compare s a hn y x r.inv).val = (compare s a hn x y r.hom).val.symm := by
  apply arrow_unique hn (realizes s a hn _)
  have he : matrix s a r.inv * matrix s a r.hom = 1 := by
    rw [← matrix_comp,Iso.hom_inv_id,matrix_id]
  rw [eq_inv_of_mul_eq_one_left he]
  exact RelativeIso.inverse _ _ (realizes s a hn _)

end NcCubic.Paper.RelativeArrows

/- Arbitrary objects of the complex fibre. Once an isomorphism
to a representative is given, transport along it is explicit. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack SchemeOrbit
open RelativeFibre.Descent RelativeScheme RelativePGL RelativeIso
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (a : Model (quotientStack s.pair.realization)) (hn : 5 ≤ n+1)
    {p q r : a.small.p.Fiber (test s)} {x y z : Frame n}
    (i : term s a x ≅ p) (j : term s a y ≅ q) (k : term s a z ≅ r)

def identify : (p ⟶ q) ≃ PoissonIso x y :=
  (i.symm.homCongr j.symm).trans (compare s a hn x y)

theorem identify_realizes (f : p ⟶ q) :
    IsArrow (frame x) (frame y) (identify s a hn i j f).val
      (matrix s a (i.hom ≫ f ≫ j.inv)) :=
  realizes s a hn _

theorem identify_id :
    (identify s a hn i i (𝟙 p)).val = Iso.refl _ := by
  change (compare s a hn x x (i.hom ≫ 𝟙 p ≫ i.inv)).val = _
  rw [Category.id_comp,Iso.hom_inv_id,compare_id]

theorem identify_comp (f : p ⟶ q) (g : q ⟶ r) :
    (identify s a hn i k (f ≫ g)).val =
      (identify s a hn i j f).val ≪≫ (identify s a hn j k g).val := by
  have e := compare_comp s a hn (i.hom ≫ f ≫ j.inv) (j.hom ≫ g ≫ k.inv)
  simp only [Category.assoc,Iso.inv_hom_id_assoc] at e
  change (compare s a hn x z (i.hom ≫ (f ≫ g) ≫ k.inv)).val = _
  rw [Category.assoc f g k.inv]
  exact e

theorem identify_inv (f : p ≅ q) :
    (identify s a hn j i f.inv).val = (identify s a hn i j f.hom).val.symm := by
  have e := compare_inv s a hn (i ≪≫ f ≪≫ j.symm)
  simp only [Iso.trans_inv,Iso.trans_hom,Iso.symm_inv,Iso.symm_hom,Category.assoc] at e
  exact e

theorem identify_unique (f : p ⟶ q) (φ : PoissonIso x y) :
    identify s a hn i j f = φ ↔
      IsArrow (frame x) (frame y) φ.val (matrix s a (i.hom ≫ f ≫ j.inv)) :=
  ⟨fun e => e ▸ identify_realizes s a hn i j f,
    fun e => Subtype.ext (arrow_unique hn (identify_realizes s a hn i j f) e)⟩

end NcCubic.Paper.RelativeArrows

/- Specifying the equation and tensor independently of the frame used
to present the object in the atlas. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Family SchemeOrbit
open RelativeFibre.Descent RelativeScheme RelativePGL RelativeIso
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (a : Model (quotientStack s.pair.realization))

structure Presentation (X : Representative (n+1) ℂ) (p : a.small.p.Fiber (test s)) where
  lift : Frame n
  value : frame lift = X
  iso : term s a lift ≅ p

variable {s a} {X Y Z : Representative (n+1) ℂ}
    {p q r : a.small.p.Fiber (test s)} (hn : 5 ≤ n+1)
    (i : Presentation s a X p) (j : Presentation s a Y q) (k : Presentation s a Z r)

def morphisms : (p ⟶ q) ≃ {φ // CarriesBivector X Y φ} := by
  obtain ⟨x,rfl,u⟩ := i
  obtain ⟨y,rfl,v⟩ := j
  exact identify s a hn u v

theorem morphisms_iff (f : p ⟶ q) (φ : {φ // CarriesBivector X Y φ}) :
    morphisms hn i j f = φ ↔ IsArrow X Y φ.val (matrix s a (i.iso.hom ≫ f ≫ j.iso.inv)) := by
  obtain ⟨x,rfl,u⟩ := i
  obtain ⟨y,rfl,v⟩ := j
  exact identify_unique s a hn u v f φ

theorem morphisms_id : (morphisms hn i i (𝟙 p)).val = Iso.refl _ := by
  obtain ⟨x,rfl,u⟩ := i
  exact identify_id s a hn u

theorem morphisms_comp (f : p ⟶ q) (g : q ⟶ r) :
    (morphisms hn i k (f ≫ g)).val =
      (morphisms hn i j f).val ≪≫ (morphisms hn j k g).val := by
  obtain ⟨x,rfl,u⟩ := i
  obtain ⟨y,rfl,v⟩ := j
  obtain ⟨z,rfl,w⟩ := k
  exact identify_comp s a hn u v w f g

theorem morphisms_inv (f : p ≅ q) :
    (morphisms hn j i f.inv).val = (morphisms hn i j f.hom).val.symm := by
  obtain ⟨x,rfl,u⟩ := i
  obtain ⟨y,rfl,v⟩ := j
  exact identify_inv s a hn u v f

end NcCubic.Paper.RelativeArrows

/- A section of the fixed Jacobi scheme over the point determines
the actual Poisson structure, on the specified equation itself. -/
namespace NcCubic.Paper.RelativeArrows
open AlgebraicGeometry CategoryTheory MvPolynomial Family SchemeOrbit
open RelativeFibre RelativeAction RelativeScheme RelativePGL RelativeIso
open JacobiEquations
open ProjectiveAut (Poisson)
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ)

def atAffine : (pt ⟶ Poisson F) ≃ (affine ℂ ⟶ Poisson F) where
  toFun x := testIso.hom ≫ x
  invFun y := testIso.inv ≫ y
  left_inv := testIso.inv_hom_id_assoc
  right_inv := testIso.hom_inv_id_assoc

def tensorEquiv :
    (pt ⟶ Poisson F) ≃ {P : Exterior (n+1) ℂ // Jacobi F.form P} :=
  (((atAffine F).trans (SchemeAut.affineHom ℂ (ChartAlgebra F.form))).trans
    (solutions F.form)).trans (Equiv.subtypeEquivRight fun P => by
      rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,MvPolynomial.map_id])

def bracketEquiv (hn : 5 ≤ n+1) : (pt ⟶ Poisson F) ≃ {D : Bivector F // D.Poisson} :=
  (tensorEquiv F).trans (F.poissonEquiv hn)

variable (x : pt ⟶ Poisson F)

abbrev bracketFrame : Frame n := atAffine F x ≫ inclusion F (Nat.succ_pos n)

abbrev specified : Representative (n+1) ℂ := ⟨F,(tensorEquiv F x).val⟩

theorem frame_specified : frame (bracketFrame F x) = specified F x := by
  let : IsAffine (affine ℂ).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  let hN := Nat.succ_pos n
  have e : valuePair (n+1) (affine ℂ) (bracketFrame F x ≫ totalInc hN) =
      RelativeFibre.pair F (atAffine F x) :=
    (congrArg (valuePair (n+1) (affine ℂ)) (inclusion_comp F hN (atAffine F x))).trans
      (value_fullPair F _)
  apply Representative.ext
  · apply Equation.ext
    change MvPolynomial.map RelativeIso.base.toRingHom
      (readBase hN (bracketFrame F x ≫ RelativeScheme.projection hN)).form = F.form
    rw [compatible,e]
    change MvPolynomial.map RelativeIso.base.toRingHom
      (MvPolynomial.map (algebraMap ℂ (Global (affine ℂ))) F.form) = _
    have h : RelativeIso.base.toRingHom.comp (algebraMap ℂ (Global (affine ℂ))) =
        RingHom.id ℂ := RingHom.ext RelativeIso.base.commutes
    rw [MvPolynomial.map_map,h,MvPolynomial.map_id]
  · change tensorBase RelativeIso.base.toRingHom
      (valuePair (n+1) (affine ℂ) (bracketFrame F x ≫ totalInc hN)).val.2 = _
    rw [e]
    exact (solutions_comp F.form RelativeIso.base (hom _ _ (atAffine F x))).symm

theorem bracket_specified (hn : 5 ≤ n+1) :
    (bracketEquiv F hn x).val = F.bivector (specified F x).tensor := rfl

end NcCubic.Paper.RelativeArrows
