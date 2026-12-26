/- Restriction of automorphisms fixing the underlying topological
space to the standard opens and their base changes. -/
module
public import NcCubic.PaperAutTransport
public import NcCubic.PaperAutRatios

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open Equation (readChart readChart_X)
open CommRingCat (ofHom)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (F : Equation (n+1) A)
  (φ : Aut (over F))

def Fixes : Prop := ∀ x : F.hypersurface, arrow F φ x = x

structure Charts where
  toRing : ∀ i, F.Chart i →+* F.Chart i
  commutes : ∀ i, Spec.map (ofHom (toRing i)) ≫ chartι F i = chartι F i ≫ arrow F φ

def charts (hφ : Fixes F φ) : Charts F φ := by
  have hr (i : Fin (n+1)) : Set.range (chartι F i ≫ arrow F φ) ⊆ Set.range (chartι F i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,(hφ _).symm⟩
  let t (i : Fin (n+1)) := IsOpenImmersion.lift (chartι F i) (chartι F i ≫ arrow F φ) (hr i)
  refine ⟨fun i => (Spec.preimage (t i)).hom,fun i => ?_⟩
  change Spec.map (Spec.preimage (t i)) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

namespace Charts
variable {F φ} (T : Charts F φ)

theorem constant (i : Fin (n+1)) (a : A) : T.toRing i (F.chart i (C a)) = F.chart i (C a) := by
  have h := congrArg (· ≫ projection F) (T.commutes i)
  rw [Category.assoc,Category.assoc (chartι F i),arrow_projection,chartι_projection,← Spec.map_comp] at h
  exact DFunLike.congr_fun (congrArg (fun x => x.hom) (Spec.map_injective h)) a

theorem eq_one (h : ∀ i p, T.toRing i p = p) : φ = 1 := by
  apply arrow_injective F
  apply (cover F).openCover.hom_ext
  intro i
  have ht : T.toRing i = RingHom.id _ := RingHom.ext (h i)
  change chartι F i ≫ arrow F φ = chartι F i ≫ arrow F 1
  rw [← T.commutes,ht,show ofHom (RingHom.id (F.Chart i)) = 𝟙 _ from rfl,Spec.map_id,
    Category.id_comp,arrow_one,Category.comp_id]

theorem specializes (G : Equation (n+1) B) (e : A →+* B) (h : G.form = map e F.form)
    (he : change F G e h φ = 1) (i : Fin (n+1)) (p : F.Chart i) :
    onChart F G e h i (T.toRing i p) = onChart F G e h i p := by
  have hu := change_transport F G e h φ
  rw [he,arrow_one,Category.id_comp] at hu
  have hk := congrArg (chartι G i ≫ ·) hu
  rw [← Category.assoc (chartι G i) (transport F G e h) (arrow F φ),chartι_transport,
    Category.assoc _ (chartι F i) (arrow F φ),← T.commutes,
    ← Category.assoc _ (Spec.map (ofHom (T.toRing i))) _,cancel_mono,← Spec.map_comp] at hk
  exact DFunLike.congr_fun (congrArg (fun x => x.hom) (Spec.map_injective hk.symm)) p

theorem ratios {R : Type} [CommRing R] (r : Form (n+1) A →+* R) (hr : r F.form = 0)
    (i j k : Fin (n+1)) (z w : Rˣ) (hz : r (X i) = z) (hw : r (X j) = w) :
    readChart r hr i z hz (T.toRing i (F.chart i (X k))) =
      readChart r hr i z hz (T.toRing i (F.chart i (X j))) *
      readChart r hr j w hw (T.toRing j (F.chart j (X k))) := by
  apply chartι_ratio F i j ((readChart r hr i z hz).comp (T.toRing i))
    ((readChart r hr j w hw).comp (T.toRing j)) _ k
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,Category.assoc,
    Category.assoc,T.commutes,T.commutes,← Category.assoc _ (chartι F i) _,
    ← Category.assoc _ (chartι F j) _,
    chartι_read F r hr i j z w hz hw]

end Charts

variable (G : Equation (n+1) B) (e : A →+* B) (h : G.form = map e F.form)

theorem fixes_of_specializes (hs : Function.Surjective (Spec.map (ofHom e)))
    (he : change F G e h φ = 1) : Fixes F φ := by
  intro x
  obtain ⟨y,hy⟩ := hs (projection F x)
  obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback (transportPullback F G e h) x y hy.symm
  have hu := change_transport F G e h φ
  rw [he,arrow_one,Category.id_comp] at hu
  rw [← hz,← Scheme.Hom.comp_apply,← hu]

end NcCubic.Paper.SchemeAut
