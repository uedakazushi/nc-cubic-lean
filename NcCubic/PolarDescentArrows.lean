/- Approximation of a morphism between two possibly different
families. Finite presentation is a hypothesis here, verified for
the noetherian model when we apply the result. -/
module
public import NcCubic.PaperAutLimit
public import NcCubic.PolarMovingBase

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation
open AlgebraicGeometry CategoryTheory Limits Family Based
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (F G : Equation (n+1) R)

abbrev HomAt (i : I R A) := (stage F i).hypersurface ⟶ (stage G i).hypersurface

structure Descends (φ : over (source F A) ≅ over (source G A)) (i : I R A)
    (a : HomAt F G i) : Prop where
  base : a ≫ projection (stage G i) = projection (stage F i)
  commutes : fromLimit F i ≫ a = φ.hom.left ≫ fromLimit G i

theorem fixed_projection (φ : over (source F A) ≅ over (source G A)) :
    (φ.hom.left ≫ proj G A) ≫ projection G = proj F A ≫ projection F := by
  have h : φ.hom.left ≫ projection (source G A) = projection (source F A) := Over.w _
  rw [Category.assoc,(square G A).w,← Category.assoc,h,(square F A).w]

theorem descend_arrow [LocallyOfFinitePresentation (projection G)]
    (φ : over (source F A) ≅ over (source G A)) :
    ∃ (i : I R A) (a : HomAt F G i), Descends F G φ i a := by
  have he : (familyCone F A).π ≫ overBase F A =
      (Functor.const _).map ((φ.hom.left ≫ proj G A) ≫ projection G) := by
    apply NatTrans.ext
    funext i
    change fromLimit F i ≫ proj F (ring i) ≫ projection F = _
    rw [← Category.assoc,transition_proj,fixed_projection]
    rfl
  obtain ⟨i,g,hg,hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (diagram F A) (overBase F A) (projection G) (familyCone F A) (familyLimit F A)
    (φ.hom.left ≫ proj G A) he
  have hb : g ≫ projection G = projection (stage F i) ≫ toBase R (ring i) :=
    hg'.trans (square F (ring i)).w
  let a := (square G (ring i)).lift g (projection (stage F i)) hb
  have ha : a ≫ proj G (ring i) = g := (square G (ring i)).lift_fst _ _ _
  have hp : a ≫ projection (stage G i) = projection (stage F i) :=
    (square G (ring i)).lift_snd _ _ _
  refine ⟨i,a,hp,(square G (ring i)).hom_ext ?_ ?_⟩
  · rw [Category.assoc,ha,Category.assoc φ.hom.left,transition_proj]
    exact hg
  · have h : φ.hom.left ≫ projection (source G A) = projection (source F A) := Over.w _
    rw [Category.assoc,hp,Category.assoc φ.hom.left,transport_projection,transport_projection,
      ← Category.assoc φ.hom.left,h]

theorem fromLimit_move {i j : I R A} (f : j ⟶ i) :
    fromLimit F j ≫ move F f = fromLimit F i :=
  transition_comp F (step f) (incl j)

theorem move_move {i j k : I R A} (f : j ⟶ i) (g : k ⟶ j) :
    move F g ≫ move F f = move F (g ≫ f) :=
  transition_comp F (step f) (step g)

theorem Descends.later {φ : over (source F A) ≅ over (source G A)}
    {i : I R A} {a : HomAt F G i} (h : Descends F G φ i a) {j : I R A} (f : j ⟶ i) :
    ∃ b : HomAt F G j, Descends F G φ j b ∧ b ≫ move G f = move F f ≫ a := by
  let b := Moving.pull (stage F i) (stage G i) (stage F j) (stage G j) (step f).toRingHom
    (form_map F (step f)) (form_map G (step f)) a h.base
  have hb : b ≫ move G f = move F f ≫ a := Moving.pull_transport _ _ _ _ _ _ _ _ _
  have hp : b ≫ projection (stage G j) = projection (stage F j) :=
    Moving.pull_projection _ _ _ _ _ _ _ _ _
  refine ⟨b,⟨hp,(transportPullback (stage G i) (stage G j) (step f).toRingHom
    (form_map G (step f))).hom_ext ?_ ?_⟩,hb⟩
  · change (fromLimit F j ≫ b) ≫ move G f = (φ.hom.left ≫ fromLimit G j) ≫ move G f
    rw [Category.assoc,hb,← Category.assoc,fromLimit_move,h.commutes,Category.assoc,fromLimit_move]
  · have hφ : φ.hom.left ≫ projection (source G A) = projection (source F A) := Over.w _
    rw [Category.assoc,hp,Category.assoc φ.hom.left,transport_projection,transport_projection,
      ← Category.assoc φ.hom.left,hφ]

theorem descend_pair [LocallyOfFinitePresentation (projection F)]
    [LocallyOfFinitePresentation (projection G)] (φ : over (source F A) ≅ over (source G A)) :
    ∃ (i : I R A) (a : HomAt F G i) (b : HomAt G F i),
      Descends F G φ i a ∧ Descends G F φ.symm i b := by
  obtain ⟨i,a,ha⟩ := descend_arrow F G φ
  obtain ⟨j,b,hb⟩ := descend_arrow G F φ.symm
  obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i j
  obtain ⟨a',ha',-⟩ := ha.later F G f
  obtain ⟨b',hb',-⟩ := hb.later G F g
  exact ⟨k,a',b',ha',hb'⟩

end NcCubic.Paper.SchemeAut.Approximation
