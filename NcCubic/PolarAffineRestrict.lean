/- Specialization of a chosen lifted chart.  If its denominator is a
unit after base change, the new chart map is defined on the whole chart. -/
module
public import NcCubic.PolarAffineData
public import NcCubic.PolarMovingChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open SchemeAut (transport chartPullback transformed)

namespace Patches
variable [IsLocalRing A] {F G : Equation (n+1) A} {φ : over F ≅ over G} (T : Patches φ)
  (F' G' : Equation (n+1) B) (e : A →+* B)
  (hF : F'.form = map e F.form) (hG : G'.form = map e G.form)

theorem specialize_chart (i : Fin (n+1))
    (s : Localization.Away (T.b i) →+* F'.Chart i)
    (hs : s.comp (loc (T.b i)) = onChart F F' e hF i) :
    ∃ t : G'.Chart i →+* F'.Chart i,
      chartι F' i ≫ (change F G F' G' e hF hG φ).hom.left =
        Spec.map (ofHom t) ≫ chartι G' i ∧
        t.comp (onChart G G' e hG i) = s.comp (T.toRing i) := by
  let a := chartι F' i ≫ (change F G F' G' e hF hG φ).hom.left
  let c := Spec.map (ofHom (s.comp (T.toRing i)))
  have he : a ≫ transport G G' e hG = c ≫ chartι G i := by
    unfold a c
    rw [Category.assoc,change_transport,← Category.assoc (chartι F' i),
      chartι_transport,← hs,CommRingCat.ofHom_comp,Spec.map_comp,
      CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc _ (Spec.map (ofHom (T.toRing i))),
      T.commutes,Category.assoc,Category.assoc,Category.assoc]
  let v := (chartPullback G G' e hG i).lift a c he
  refine ⟨(Spec.preimage v).hom,?_,?_⟩
  · change a = Spec.map (Spec.preimage v) ≫ _
    rw [Spec.map_preimage]
    exact ((chartPullback G G' e hG i).lift_fst a c he).symm
  · have h : Spec.map (Spec.preimage v) ≫ Spec.map (ofHom (onChart G G' e hG i)) = c := by
      rw [Spec.map_preimage]
      exact (chartPullback G G' e hG i).lift_snd a c he
    rw [← Spec.map_comp] at h
    exact congrArg (fun f => f.hom) (Spec.map_injective h)

theorem specialized_ratio (g : Change (n+1) B)
    (hg : Induces (change F G F' G' e hF hG φ) g)
    (i : Fin (n+1)) (hu : IsUnit (onChart F F' e hF i (T.b i))) (a : Fin (n+1)) :
    onChart F F' e hF i (T.w i a) * transformed F' g.1 i i =
      onChart F F' e hF i (T.b i) ^ T.r * transformed F' g.1 i a := by
  let s : Localization.Away (T.b i) →+* F'.Chart i := IsLocalization.Away.lift (T.b i) hu
  have hs (x : F.Chart i) : s (loc (T.b i) x) = onChart F F' e hF i x :=
    IsLocalization.Away.lift_eq _ hu x
  obtain ⟨t,ht,ht'⟩ := T.specialize_chart F' G' e hF hG i s (RingHom.ext hs)
  obtain ⟨h,hg⟩ := hg
  rw [← hg] at ht
  have hrat : transformed F' g.1 i a =
      transformed F' g.1 i i * t (G'.chart i (X a)) := by
    apply RelativePGL.LinearChange.transformed_ratio F' G' g h i i (RingHom.id _) t _ a
    rw [show ofHom (RingHom.id (F'.Chart i)) = 𝟙 _ from rfl,Spec.map_id,Category.id_comp]
    exact ht
  have hx : t (G'.chart i (X a)) = s (T.toRing i (G.chart i (X a))) := by
    have h0 := DFunLike.congr_fun ht' (G.chart i (X a))
    change t (G'.chart i (map e (X a))) = _ at h0
    rw [map_X] at h0
    exact h0
  have hw := congrArg s (T.ratio i a)
  rw [map_mul,map_pow,hs,hs,← hx] at hw
  rw [hw,hrat]
  ac_rfl

end Patches
end NcCubic.Paper.Moving
