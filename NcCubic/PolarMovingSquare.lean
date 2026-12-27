/- A prescribed linear representative of the specialization lifts across
a square-zero thickening, even for two different moving equations. -/
module
public import NcCubic.PolarMovingOverlap
public import NcCubic.PolarMovingMatrix
public import NcCubic.PolarMovingNormalize

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over chartι cover transformed)
open CommRingCat (ofHom)
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {F G : Equation (n+1) A} (φ : over F ≅ over G)

theorem Charts.induces {φ : over F ≅ over G} (T : Charts φ)
    (hN : 2 ≤ n+1) (M : GLN (n+1) A)
    (hr : ∀ i k, transformed F M i k = transformed F M i i * T.toRing i (G.chart i (X k))) :
    ∃ u : Aˣ, Induces φ (M,u) := by
  have hd : F.form ∣ transform M⁻¹ G.form := by
    rw [F.dvd_iff_chart hN (transform_homogeneous G.homogeneous _)]
    intro i
    exact ratio_equation F G M i i (RingHom.id _) (T.toRing i) (T.constant i) (hr i)
  obtain ⟨u,hu⟩ := exists_scale F G M hd
  refine ⟨u,hu,iso_ext ?_⟩
  apply (cover F).openCover.hom_ext
  intro i
  have hs := map_chart F G (M,u) hu i i (RingHom.id _) (T.toRing i) (T.constant i) (hr i)
  rw [show ofHom (RingHom.id (F.Chart i)) = 𝟙 _ from rfl,Spec.map_id,Category.id_comp,
    T.commutes] at hs
  exact hs

theorem identity_change (H : Equation (n+1) B) (g : Change (n+1) B)
    (hg : Change.cubic g H.form = H.form) (hm : g.1 = 1) : g = 1 := by
  refine Prod.ext hm ?_
  apply scale_unique H H (1 : GLN (n+1) B)
  · rw [← hm]
    exact hg
  · exact Change.cubic_one _

variable [Algebra ℂ A] (hN : 4 ≤ n+1)
  (H : Equation (n+1) B) (e : A →+* B)
  (he : Function.Surjective e) (hk : RingHom.ker e ^ 2 = ⊥)

include hN he hk in
theorem squareZero_identity (hF : H.form = map e F.form) (hG : H.form = map e G.form)
    (hs : change F G H H e hF hG φ = Iso.refl _) :
    ∃ g : Change (n+1) A, Change.base e g = 1 ∧ Induces φ g := by
  let T := charts φ H e hF hG he hk hs
  obtain ⟨L,hL,hd⟩ := displacement F hN T.diff T.diagonal
    (T.overlap H e hF hG he hk hs) e (T.diff_base H e hF hG hs)
  obtain ⟨M,hM,hm⟩ := integrate e he hk L hL
  obtain ⟨u,hu⟩ := T.induces (by omega) M
    (fun i j => integrate_ratio e he hk F L hL M hM i j _ (hd i j))
  exact ⟨(M,u),identity_change H _ (hu.change H H e hF hG).choose hm,hu⟩

include hN he hk in
/-- Lifting with the prescribed representative on the reduction. -/
theorem squareZero (F' G' : Equation (n+1) B)
    (hF : F'.form = map e F.form) (hG : G'.form = map e G.form)
    (g : Change (n+1) B) (hs : Induces (change F G F' G' e hF hG φ) g) :
    ∃ k : Change (n+1) A, Change.base e k = g ∧ Induces φ k := by
  obtain ⟨k,rfl⟩ := lift_change e he hk g
  obtain ⟨U,hU,ψ,hψ,h⟩ := normalize φ F' G' e hF hG k hs
  obtain ⟨l,hl,he'⟩ := squareZero_identity ψ hN G' e he hk hU hG hψ
  exact ⟨l*k,by rw [map_mul,hl,one_mul],h l he'⟩

end NcCubic.Paper.Moving
