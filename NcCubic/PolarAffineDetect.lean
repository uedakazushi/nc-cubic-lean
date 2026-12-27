/- Testing divisibility on a principal refinement of the standard cover.
Use maps from local rings, so equality detects nilpotents as well. -/
module
public import NcCubic.PolarAffineCover
public import NcCubic.PolarMovingChart
public import Mathlib.RingTheory.LocalProperties.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open SchemeAut (transformed chartι_ratio)

theorem transformed_identity (F : Equation (n+1) A) (i k : Fin (n+1)) :
    transformed F 1 i k = F.chart i (X k) := by
  have hx := transform_X (1 : GLN (n+1) A) k
  rw [inv_one,transform_one,AlgHom.id_apply] at hx
  exact congrArg (F.chart i) hx.symm

theorem chart_overlap (F : Equation (n+1) A) (i j : Fin (n+1))
    (s : F.Chart i →+* B) (t : F.Chart j →+* B)
    (h : Spec.map (ofHom s) ≫ chartι F i = Spec.map (ofHom t) ≫ chartι F j)
    {d : ℕ} {p : Form (n+1) A} (hp : p.IsHomogeneous d) :
    s (F.chart i p) = s (F.chart i (X j)) ^ d * t (F.chart j p) := by
  have hc := chart_constant F F i j s t (Iso.refl (over F)) (by
    change Spec.map (ofHom s) ≫ chartι F i ≫ 𝟙 _ = _
    rw [Category.comp_id,h])
  have he := ratio_homogeneous F F 1 i j s t hc (fun k => by
    rw [transformed_identity,transformed_identity]
    exact chartι_ratio F i j s t h k) hp
  rwa [inv_one,transform_one,AlgHom.id_apply,transformed_identity] at he

namespace Patches
variable [IsLocalRing A] {F G : Equation (n+1) A} {φ : over F ≅ over G} (T : Patches φ)

theorem local_factor [IsLocalRing B] (q : Spec (CommRingCat.of B) ⟶ F.hypersurface) :
    ∃ j, ∃ t : Localization.Away (T.b j) →+* B,
      q = Spec.map (ofHom t) ≫ T.source j := by
  obtain ⟨j,hj⟩ := T.cover (q (IsLocalRing.closedPoint B))
  have hr : Set.range q ⊆ Set.range (T.source j) := by
    rintro _ ⟨z,rfl⟩
    exact (IsLocalRing.specializes_closedPoint z).mem_open
      ((T.source j).isOpenEmbedding.isOpen_range.preimage q.continuous) hj
  let w := IsOpenImmersion.lift (T.source j) q hr
  refine ⟨j,(Spec.preimage w).hom,?_⟩
  change q = Spec.map (Spec.preimage w) ≫ _
  rw [Spec.map_preimage]
  exact (IsOpenImmersion.lift_fac _ _ _).symm

theorem local_test [IsLocalRing B] {d : ℕ} {p : Form (n+1) A}
    (hp : p.IsHomogeneous d) (h : ∀ i, loc (T.b i) (F.chart i p) = 0)
    (i : Fin (n+1)) (s : F.Chart i →+* B) : s (F.chart i p) = 0 := by
  obtain ⟨j,t,ht⟩ := T.local_factor (B := B) (Spec.map (ofHom s) ≫ chartι F i)
  let u := t.comp (loc (T.b j))
  have hu : Spec.map (ofHom s) ≫ chartι F i = Spec.map (ofHom u) ≫ chartι F j := by
    unfold u
    rw [ht,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rw [chart_overlap F i j s u hu hp]
  unfold u
  rw [RingHom.comp_apply,h,map_zero,mul_zero]

theorem eq_zero_of_local_tests {R : Type} [CommRing R] (x : R)
    (h : ∀ (S : Type) [CommRing S] [IsLocalRing S] (s : R →+* S), s x = 0) :
    x = 0 := by
  apply eq_zero_of_localization
  intro J hJ
  exact h (Localization.AtPrime J) (algebraMap _ _)

theorem dvd_of_patches (hN : 2 ≤ n+1) {d : ℕ} {p : Form (n+1) A}
    (hp : p.IsHomogeneous d) (h : ∀ i, loc (T.b i) (F.chart i p) = 0) : F.form ∣ p := by
  rw [F.dvd_iff_chart hN hp]
  intro i
  exact eq_zero_of_local_tests _ fun _ _ _ s => T.local_test hp h i s

end Patches
end NcCubic.Paper.Moving
