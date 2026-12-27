/- Inversion on the two-ended relation of the slice exchanges
the projections. Thus if the reach map is étale, both projections
of the restricted relation are étale. -/
module
public import NcCubic.StackQuotientSlicePoints

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Dim
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
    {D Z : Over S} {a : D ⟶ G.arrows} {b : D ⟶ Z} {i : Z ⟶ G.objects}
    (h : IsPullback a b G.source i)
    {W : Over S} {p : W ⟶ D} {r : W ⟶ Z}
    (k : IsPullback p r (a ≫ G.target) i)

include h k in
theorem swap : ∃ j : W ⟶ W, j ≫ j = 𝟙 W ∧ j ≫ r = p ≫ b := by
  have hs : (p ≫ a ≫ G.inverse) ≫ G.source = r ≫ i := by
    rw [Category.assoc,Category.assoc,G.source_inverse,k.w]
  let d := h.lift (p ≫ a ≫ G.inverse) r hs
  have ha : d ≫ a = p ≫ a ≫ G.inverse := h.lift_fst _ _ _
  have hb : d ≫ b = r := h.lift_snd _ _ _
  have ht : d ≫ a ≫ G.target = (p ≫ b) ≫ i := by
    rw [← Category.assoc,ha,Category.assoc,Category.assoc,G.target_inverse,h.w,
      Category.assoc]
  let j := k.lift d (p ≫ b) ht
  have hp : j ≫ p = d := k.lift_fst _ _ _
  have hr : j ≫ r = p ≫ b := k.lift_snd _ _ _
  refine ⟨j,k.hom_ext (h.hom_ext ?_ ?_) ?_,hr⟩
  · rw [Category.assoc j j p,hp,Category.assoc,ha,← Category.assoc,hp,
      ← Category.assoc,ha,Category.assoc,Category.assoc,groupoidInverse_involutive,
      Category.comp_id,Category.id_comp]
  · rw [Category.assoc j j p,hp,Category.assoc,hb,hr,Category.id_comp]
  · rw [Category.assoc,hr,← Category.assoc,hp,hb,Category.id_comp]

include h k in
theorem projections (hf : Etale (a ≫ G.target).left) :
    Etale (p ≫ b).left ∧ Etale r.left := by
  have hh : IsPullback p.left r.left (a ≫ G.target).left i.left :=
    k.map (Over.forget S)
  have he : Etale r.left := MorphismProperty.of_isPullback (P := @Etale) hh hf
  obtain ⟨j,hj,hw⟩ := swap h k
  let e : W ≅ W := ⟨j,j,hj,hj⟩
  have : IsIso j.left := ((Over.forget S).mapIso e).isIso_hom
  refine ⟨?_,he⟩
  rw [← hw,Over.comp_left]
  infer_instance

end NcCubic.Paper.StackQuotient.Dim
