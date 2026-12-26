/- Descent of a scheme automorphism to a finite-type complex
subalgebra. Factoring through the fixed cubic handles each arrow.
The inverse identities hold after one further enlargement of the
subalgebra. -/
module
public import NcCubic.PaperAutLimit

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation
open AlgebraicGeometry CategoryTheory Limits Family Constant
open CommRingCat (ofHom)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ) {A : Type} [CommRing A] [Algebra ℂ A]

abbrev EndAt (i : I A) := (stage F i).hypersurface ⟶ (stage F i).hypersurface

structure Descends (φ : aut F A) (i : I A) (a : EndAt F i) : Prop where
  base : a ≫ projection (stage F i) = projection (stage F i)
  commutes : fromLimit F i ≫ a = arrow (source F A) φ ≫ fromLimit F i

theorem fixed_projection (φ : aut F A) :
    (arrow (source F A) φ ≫ proj F A) ≫ projection F = proj F A ≫ projection F := by
  rw [Category.assoc,(square F A).w,← Category.assoc,arrow_projection]

theorem descend_arrow (hN : 2 ≤ n+1) (φ : aut F A) :
    ∃ (i : I A) (a : EndAt F i), Descends F φ i a := by
  have : Smooth (projection F) := LinearAction.smooth F hN
  have he : (familyCone F A).π ≫ overComplex F A =
      (Functor.const _).map ((arrow (source F A) φ ≫ proj F A) ≫ projection F) := by
    apply NatTrans.ext
    funext i
    change fromLimit F i ≫ proj F (ring i) ≫ projection F = _
    rw [← Category.assoc,transition_proj,fixed_projection]
    rfl
  obtain ⟨i,g,hg,hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (diagram F A) (overComplex F A) (projection F) (familyCone F A) (familyLimit F A)
    (arrow (source F A) φ ≫ proj F A) he
  have hb : g ≫ projection F = projection (stage F i) ≫ toComplex (ring i) :=
    hg'.trans (square F (ring i)).w
  let a := (square F (ring i)).lift g (projection (stage F i)) hb
  have ha : a ≫ proj F (ring i) = g := (square F (ring i)).lift_fst _ _ _
  have hp : a ≫ projection (stage F i) = projection (stage F i) := (square F (ring i)).lift_snd _ _ _
  refine ⟨i,a,hp,(square F (ring i)).hom_ext ?_ ?_⟩
  · rw [Category.assoc,ha,Category.assoc (arrow _ _),transition_proj]
    exact hg
  · rw [Category.assoc,hp,Category.assoc (arrow _ _),transport_projection,
      ← Category.assoc (arrow _ _),arrow_projection]

theorem fromLimit_move {i j : I A} (f : j ⟶ i) :
    fromLimit F j ≫ move F f = fromLimit F i :=
  transition_comp F (step f) (incl j)

theorem move_move {i j k : I A} (f : j ⟶ i) (g : k ⟶ j) :
    move F g ≫ move F f = move F (g ≫ f) :=
  transition_comp F (step f) (step g)

theorem Descends.later {φ : aut F A} {i : I A} {a : EndAt F i}
    (h : Descends F φ i a) {j : I A} (f : j ⟶ i) :
    ∃ b : EndAt F j, Descends F φ j b ∧ b ≫ move F f = move F f ≫ a := by
  let b := pullEnd (stage F i) (stage F j) (step f).toRingHom (form_map F (step f)) a h.base
  have hb : b ≫ move F f = move F f ≫ a := pullEnd_transport _ _ _ _ _ _
  have hp : b ≫ projection (stage F j) = projection (stage F j) := pullEnd_projection _ _ _ _ _ _
  refine ⟨b,⟨hp,(transportPullback (stage F i) (stage F j) (step f).toRingHom
    (form_map F (step f))).hom_ext ?_ ?_⟩,hb⟩
  · change (fromLimit F j ≫ b) ≫ move F f = (arrow _ _ ≫ fromLimit F j) ≫ move F f
    rw [Category.assoc,hb,← Category.assoc,fromLimit_move,h.commutes,Category.assoc,fromLimit_move]
  · rw [Category.assoc,hp,Category.assoc (arrow _ _),transport_projection,
      ← Category.assoc (arrow _ _),arrow_projection]

theorem descend_pair (hN : 2 ≤ n+1) (φ ψ : aut F A) :
    ∃ (i : I A) (a b : EndAt F i), Descends F φ i a ∧ Descends F ψ i b := by
  obtain ⟨i,a,ha⟩ := descend_arrow F hN φ
  obtain ⟨j,b,hb⟩ := descend_arrow F hN ψ
  obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i j
  obtain ⟨a',ha',-⟩ := ha.later F f
  obtain ⟨b',hb',-⟩ := hb.later F g
  exact ⟨k,a',b',ha',hb'⟩

theorem eventual_identity (hN : 2 ≤ n+1) {i : I A} (a : EndAt F i)
    (ha : a ≫ projection (stage F i) = projection (stage F i))
    (h : fromLimit F i ≫ a = fromLimit F i) :
    ∃ (j : I A) (f : j ⟶ i), move F f ≫ a = move F f := by
  have : Smooth (projection F) := LinearAction.smooth F hN
  have he : (overComplex F A).app i = (a ≫ proj F (ring i)) ≫ projection F := by
    change proj F (ring i) ≫ projection F = _
    rw [Category.assoc,(square F (ring i)).w,← Category.assoc,ha]
  obtain ⟨j,f,hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (diagram F A) (overComplex F A) (projection F) (familyCone F A) (familyLimit F A)
    (a ≫ proj F (ring i)) (proj F (ring i)) he rfl
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) h)
  refine ⟨j,f,(square F (ring i)).hom_ext ?_ ?_⟩
  · rw [Category.assoc]; exact hf
  · rw [Category.assoc,ha]

theorem Descends.cancel {φ ψ : aut F A} {i : I A} {a b : EndAt F i}
    (ha : Descends F φ i a) (hb : Descends F ψ i b) (h : ψ * φ = 1) :
    fromLimit F i ≫ a ≫ b = fromLimit F i := by
  rw [← Category.assoc,ha.commutes,Category.assoc,hb.commutes,← Category.assoc,← arrow_mul,
    h,arrow_one,Category.id_comp]

theorem Descends.inverse (hN : 2 ≤ n+1) {φ : aut F A} {i : I A} {a b : EndAt F i}
    (ha : Descends F φ i a) (hb : Descends F φ⁻¹ i b) :
    ∃ (k : I A) (f : k ⟶ i), move F f ≫ a ≫ b = move F f ∧ move F f ≫ b ≫ a = move F f := by
  obtain ⟨j,f,hf⟩ := eventual_identity F hN (a ≫ b) (by rw [Category.assoc,hb.base,ha.base])
    (ha.cancel F hb (inv_mul_cancel _))
  obtain ⟨l,g,hg⟩ := eventual_identity F hN (b ≫ a) (by rw [Category.assoc,ha.base,hb.base])
    (hb.cancel F ha (mul_inv_cancel _))
  obtain ⟨k,p,q,-⟩ := IsCofilteredOrEmpty.cone_objs j l
  refine ⟨k,p ≫ f,?_,?_⟩
  · rw [← move_move,Category.assoc,hf]
  · rw [Subsingleton.elim (p ≫ f) (q ≫ g),← move_move,Category.assoc,hg]

theorem later_cancel {i k : I A} (f : k ⟶ i) {a b : EndAt F i} {x y : EndAt F k}
    (hx : x ≫ move F f = move F f ≫ a) (hy : y ≫ move F f = move F f ≫ b)
    (hxp : x ≫ projection (stage F k) = projection (stage F k))
    (hyp : y ≫ projection (stage F k) = projection (stage F k))
    (hf : move F f ≫ a ≫ b = move F f) :
    x ≫ y = 𝟙 _ := by
  apply (transportPullback (stage F i) (stage F k) (step f).toRingHom (form_map F (step f))).hom_ext
  · change (x ≫ y) ≫ move F f = 𝟙 _ ≫ move F f
    rw [Category.assoc,hy,← Category.assoc,hx,Category.assoc,hf,Category.id_comp]
  · rw [Category.assoc,hyp,hxp,Category.id_comp]

theorem descent (hN : 2 ≤ n+1) (φ : aut F A) :
    ∃ (k : I A) (ψ : aut F (ring k)), extend F (incl k) ψ = φ := by
  obtain ⟨i,a,b,ha,hb⟩ := descend_pair F hN φ φ⁻¹
  obtain ⟨k,f,hf,hg⟩ := ha.inverse F hN hb
  obtain ⟨x,hx,he⟩ := ha.later F f
  obtain ⟨y,hy,hj⟩ := hb.later F f
  let w : (stage F k).hypersurface ≅ (stage F k).hypersurface :=
    ⟨x,y,later_cancel F f he hj hx.base hy.base hf,later_cancel F f hj he hy.base hx.base hg⟩
  let ψ : aut F (ring k) := Aut.of (Over.isoMk w hx.base)
  refine ⟨k,ψ,transport_ext (stage F k) (source F A) (incl k).toRingHom (form_map F (incl k)) ?_⟩
  rw [extend,change_transport]
  exact hx.commutes

end NcCubic.Paper.SchemeAut.Approximation
