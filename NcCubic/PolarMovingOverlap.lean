/- On a square-zero thickening an isomorphism specializing to the
identity maps each standard open into the corresponding standard open.
The differences of the ratios on these opens satisfy the quotient rule. -/
module
public import NcCubic.PolarMovingChart
public import NcCubic.PolarMovingTangent
public import NcCubic.PaperAutSquareZero

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over projection transport transport_preimage transportPullback
  chartι chartι_range chartι_transport chartι_read chartι_ratio chartPushout onChart
  ker_le_map_of_isPushout squareZero_mul squareZero_map ratio_derivation)
open Equation (readChart readChart_X)
open CommRingCat (ofHom)
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {F G : Equation (n+1) A} (φ : over F ≅ over G)

structure Charts where
  toRing : ∀ i, G.Chart i →+* F.Chart i
  commutes : ∀ i, Spec.map (ofHom (toRing i)) ≫ chartι G i = chartι F i ≫ φ.hom.left

variable (H : Equation (n+1) B) (e : A →+* B)
  (hF : H.form = map e F.form) (hG : H.form = map e G.form)
  (he : Function.Surjective e) (hk : RingHom.ker e ^ 2 = ⊥)
  (hs : change F G H H e hF hG φ = Iso.refl _)

include he hk hs in
theorem standard (i : Fin (n+1)) :
    Set.range (chartι F i ≫ φ.hom.left) ⊆ Set.range (chartι G i) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := SchemeAut.surjective_of_squareZero e he hk (projection F (chartι F i x))
  obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback (transportPullback F H e hF)
    (chartι F i x) y hy.symm
  have hu := change_transport F G H H e hF hG φ
  rw [hs] at hu
  have ha : transport G H e hG = transport F H e hF ≫ φ.hom.left :=
    (Category.id_comp _).symm.trans hu
  change φ.hom.left (chartι F i x) ∈ (chartι G i).opensRange
  rw [chartι_range,← hz]
  change (transport F H e hF ≫ φ.hom.left) z ∈ G.standardOpen i
  rw [← ha]
  change z ∈ transport G H e hG ⁻¹ᵁ G.standardOpen i
  rw [transport_preimage,← transport_preimage F H e hF,← chartι_range]
  exact ⟨x,hz.symm⟩

include he hk hs in
def charts : Charts φ := by
  let t (i : Fin (n+1)) := IsOpenImmersion.lift (chartι G i) (chartι F i ≫ φ.hom.left)
    (standard φ H e hF hG he hk hs i)
  refine ⟨fun i => (Spec.preimage (t i)).hom,fun i => ?_⟩
  change Spec.map (Spec.preimage (t i)) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

namespace Charts
variable {φ} (T : Charts φ)

def diff (i k : Fin (n+1)) : F.Chart i := T.toRing i (G.chart i (X k)) - F.chart i (X k)

theorem diagonal (i : Fin (n+1)) : T.diff i i = 0 := by
  rw [diff,G.chart_self,F.chart_self,map_one,sub_self]

theorem constant (i : Fin (n+1)) (a : A) : F.chart i (C a) = T.toRing i (G.chart i (C a)) := by
  exact chart_constant F G i i (RingHom.id _) (T.toRing i) φ (by
    rw [show ofHom (RingHom.id (F.Chart i)) = 𝟙 _ from rfl,Spec.map_id,Category.id_comp,
      T.commutes]) a

include hs in
theorem specializes (i : Fin (n+1)) (p : Form (n+1) A) :
    onChart F H e hF i (T.toRing i (G.chart i p)) = onChart F H e hF i (F.chart i p) := by
  have hu := change_transport F G H H e hF hG φ
  rw [hs] at hu
  have ha : transport G H e hG = transport F H e hF ≫ φ.hom.left :=
    (Category.id_comp _).symm.trans hu
  have hb := congrArg (chartι H i ≫ ·) ha
  rw [chartι_transport,← Category.assoc (chartι H i),chartι_transport,
    Category.assoc _ (chartι F i) _,← T.commutes,← Category.assoc _ (Spec.map (ofHom (T.toRing i))) _,
    cancel_mono,← Spec.map_comp] at hb
  have h := DFunLike.congr_fun (congrArg (fun x => x.hom) (Spec.map_injective hb.symm)) (G.chart i p)
  exact h

include hs in
theorem diff_base (i j : Fin (n+1)) : F.baseChart e i (T.diff i j) = 0 := by
  have hf : H = F.base e := Equation.ext hF
  subst H
  rw [diff,map_sub,sub_eq_zero]
  exact T.specializes _ e hF hG hs i (X j)

variable {R : Type} [CommRing R] (r : Form (n+1) A →+* R) (hr : r F.form = 0)

theorem natural (i : Fin (n+1)) (u : F.Chart i →+* R) :
    Spec.map (ofHom (u.comp (T.toRing i))) ≫ chartι G i =
      (Spec.map (ofHom u) ≫ chartι F i) ≫ φ.hom.left := by
  rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  have h := congrArg (Spec.map (ofHom u) ≫ ·) (T.commutes i)
  exact h.trans (Category.assoc (Spec.map (ofHom u)) (chartι F i) φ.hom.left).symm

theorem ratios (i j k : Fin (n+1)) (z w : Rˣ) (hz : r (X i) = z) (hw : r (X j) = w) :
    readChart r hr i z hz (T.toRing i (G.chart i (X k))) =
      readChart r hr i z hz (T.toRing i (G.chart i (X j))) *
      readChart r hr j w hw (T.toRing j (G.chart j (X k))) := by
  apply chartι_ratio G i j ((readChart r hr i z hz).comp (T.toRing i))
    ((readChart r hr j w hw).comp (T.toRing j)) _ k
  have h := congrArg (· ≫ φ.hom.left) (chartι_read F r hr i j z w hz hw)
  exact (T.natural i _).trans (h.trans (T.natural j _).symm)

include he hs in
theorem diff_mem (i j : Fin (n+1)) (z : Rˣ) (hz : r (X i) = z) :
    readChart r hr i z hz (T.diff i j) ∈ (RingHom.ker e).map (r.comp C) := by
  have hk' : T.diff i j ∈ RingHom.ker (onChart F H e hF i) :=
    RingHom.mem_ker.mpr (by rw [diff,map_sub,T.specializes _ e hF hG hs,sub_self])
  have ht : (readChart r hr i z hz).comp (algebraMap A (F.Chart i)) = r.comp C := by
    apply RingHom.ext
    intro a
    change readChart r hr i z hz (F.chart i (C a)) = r (C a)
    rw [Equation.readChart_chart,dilate,eval₂Hom_C]
    rfl
  rw [← ht,← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ (ker_le_map_of_isPushout _ _ _ _ (chartPushout F H e hF i) he hk')

include he hk hs in
theorem overlap : LinearAction.Tangent.Overlap F T.diff := by
  intro R _ r hr i j k z w hz hw
  have h := chartι_read F r hr i j z w hz hw
  have hn := squareZero_mul _ (squareZero_map _ hk (r.comp C))
    (T.diff_mem H e hF hG he hs r hr i j z hz)
    (T.diff_mem H e hF hG he hs r hr j k w hw)
  simp only [LinearAction.Tangent.output,diff,map_sub,map_mul] at hn ⊢
  exact ratio_derivation (z : R) (w : R) _ _ _ _ _ _ ((readChart_X r hr i z hz j).trans hw)
    (chartι_ratio F i j _ _ h k) (T.ratios r hr i j k z w hz hw) hn

end Charts
end NcCubic.Paper.Moving
