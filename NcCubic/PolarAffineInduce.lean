/- The converse: the cleared chart equations of an invertible matrix
recover both the scalar multiplying the cubic and the original isomorphism. -/
module
public import NcCubic.PolarAffineDetect

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open SchemeAut (transformed)

namespace Patches
variable [IsLocalRing A] {F G : Equation (n+1) A} {φ : over F ≅ over G} (T : Patches φ)
  (M : GLN (n+1) A)

theorem induces_on_patches (hN : 2 ≤ n+1)
    (hr : ∀ i a, loc (T.b i) (transformed F M i a) =
      loc (T.b i) (transformed F M i i) * T.toRing i (G.chart i (X a))) :
    ∃ u : Aˣ, Induces φ (M,u) := by
  have hd : F.form ∣ transform M⁻¹ G.form := by
    apply T.dvd_of_patches hN (transform_homogeneous G.homogeneous _)
    intro i
    exact ratio_equation F G M i i (loc (T.b i)) (T.toRing i)
      (fun a => (T.constant i a).symm) (hr i)
  obtain ⟨u,hu⟩ := exists_scale F G M hd
  refine ⟨u,hu,iso_ext ?_⟩
  change RelativePGL.LinearChange.map F G (M,u) hu = φ.hom.left
  apply T.hom_ext (Y := G.hypersurface)
  intro i
  have hs := map_chart F G (M,u) hu i i (loc (T.b i)) (T.toRing i)
    (fun a => (T.constant i a).symm) (hr i)
  exact (Category.assoc _ (chartι F i) _).trans
    ((hs.trans (T.commutes i)).trans (Category.assoc _ (chartι F i) _).symm)

theorem induces (hN : 2 ≤ n+1)
    (hr : ∀ i a, T.w i a * transformed F M i i = T.b i ^ T.r * transformed F M i a) :
    ∃ u : Aˣ, Induces φ (M,u) := by
  apply T.induces_on_patches M hN
  intro i a
  have hu : IsUnit (loc (T.b i) (T.b i)) := IsLocalization.Away.algebraMap_isUnit _
  apply (hu.pow T.r).mul_left_cancel
  have he := congrArg (loc (T.b i)) (hr i a)
  rw [map_mul,map_mul,map_pow,T.ratio] at he
  rw [← he]
  ac_rfl

end Patches
end NcCubic.Paper.Moving
