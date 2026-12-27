/- Spread both inverse identities out to a single larger algebra.
All arrows here are morphisms over the corresponding coefficient scheme. -/
module
public import NcCubic.PolarDescentArrows

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation
open AlgebraicGeometry CategoryTheory Limits Family Based
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (F G : Equation (n+1) R)

theorem eventual_identity [LocallyOfFinitePresentation (projection F)] {i : I R A} (a : HomAt F F i)
    (ha : a ≫ projection (stage F i) = projection (stage F i))
    (h : fromLimit F i ≫ a = fromLimit F i) :
    ∃ (j : I R A) (f : j ⟶ i), move F f ≫ a = move F f := by
  have he : (overBase F A).app i = (a ≫ proj F (ring i)) ≫ projection F := by
    change proj F (ring i) ≫ projection F = _
    rw [Category.assoc,(square F (ring i)).w,← Category.assoc,ha]
  obtain ⟨j,f,hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (diagram F A) (overBase F A) (projection F) (familyCone F A) (familyLimit F A)
    (a ≫ proj F (ring i)) (proj F (ring i)) he rfl
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) h)
  refine ⟨j,f,(square F (ring i)).hom_ext ?_ ?_⟩
  · rw [Category.assoc]; exact hf
  · rw [Category.assoc,ha]

theorem Descends.cancel {φ : over (source F A) ≅ over (source G A)}
    {i : I R A} {a : HomAt F G i} {b : HomAt G F i}
    (ha : Descends F G φ i a) (hb : Descends G F φ.symm i b) :
    fromLimit F i ≫ a ≫ b = fromLimit F i := by
  have h : φ.hom.left ≫ φ.symm.hom.left = 𝟙 _ :=
    congrArg (fun z => z.left) φ.hom_inv_id
  rw [← Category.assoc,ha.commutes,Category.assoc,hb.commutes,← Category.assoc,h]
  exact Category.id_comp (fromLimit F i)

theorem Descends.inverse [LocallyOfFinitePresentation (projection F)]
    [LocallyOfFinitePresentation (projection G)] {φ : over (source F A) ≅ over (source G A)}
    {i : I R A} {a : HomAt F G i} {b : HomAt G F i}
    (ha : Descends F G φ i a) (hb : Descends G F φ.symm i b) :
    ∃ (k : I R A) (f : k ⟶ i),
      move F f ≫ a ≫ b = move F f ∧ move G f ≫ b ≫ a = move G f := by
  obtain ⟨j,f,hf⟩ := eventual_identity F (a ≫ b) (by rw [Category.assoc,hb.base,ha.base])
    (ha.cancel F G hb)
  obtain ⟨l,g,hg⟩ := eventual_identity G (b ≫ a) (by rw [Category.assoc,ha.base,hb.base])
    (hb.cancel G F ha)
  obtain ⟨k,p,q,-⟩ := IsCofilteredOrEmpty.cone_objs j l
  refine ⟨k,p ≫ f,?_,?_⟩
  · rw [← move_move,Category.assoc,hf]
  · rw [Subsingleton.elim (p ≫ f) (q ≫ g),← move_move,Category.assoc,hg]

theorem later_cancel {i k : I R A} (f : k ⟶ i)
    {a : HomAt F G i} {b : HomAt G F i} {x : HomAt F G k} {y : HomAt G F k}
    (hx : x ≫ move G f = move F f ≫ a) (hy : y ≫ move F f = move G f ≫ b)
    (hxp : x ≫ projection (stage G k) = projection (stage F k))
    (hyp : y ≫ projection (stage F k) = projection (stage G k))
    (hf : move F f ≫ a ≫ b = move F f) :
    x ≫ y = 𝟙 _ := by
  apply (transportPullback (stage F i) (stage F k) (step f).toRingHom (form_map F (step f))).hom_ext
  · change (x ≫ y) ≫ move F f = 𝟙 _ ≫ move F f
    rw [Category.assoc,hy,← Category.assoc,hx,Category.assoc,hf,Category.id_comp]
  · rw [Category.assoc,hyp,hxp,Category.id_comp]

theorem descent_iso [LocallyOfFinitePresentation (projection F)]
    [LocallyOfFinitePresentation (projection G)] (φ : over (source F A) ≅ over (source G A)) :
    ∃ (k : I R A) (ψ : over (stage F k) ≅ over (stage G k)),
      Moving.change (stage F k) (stage G k) (source F A) (source G A) (incl k).toRingHom
        (form_map F (incl k)) (form_map G (incl k)) ψ = φ := by
  obtain ⟨i,a,b,ha,hb⟩ := descend_pair F G φ
  obtain ⟨k,f,hf,hg⟩ := ha.inverse F G hb
  obtain ⟨x,hx,he⟩ := ha.later F G f
  obtain ⟨y,hy,hj⟩ := hb.later G F f
  let w : (stage F k).hypersurface ≅ (stage G k).hypersurface :=
    ⟨x,y,later_cancel F G f he hj hx.base hy.base hf,later_cancel G F f hj he hy.base hx.base hg⟩
  let ψ : over (stage F k) ≅ over (stage G k) := Over.isoMk w hx.base
  exact ⟨k,ψ,Moving.change_eq _ _ _ _ _ _ _ _ _ hx.commutes.symm⟩

end NcCubic.Paper.SchemeAut.Approximation
