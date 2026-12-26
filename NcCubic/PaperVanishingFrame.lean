/- Local frames for Serre twists, including negative degrees. On
overlaps the transition formula is stated with natural powers only,
so that it is meaningful in the actual ring of sections. -/
module

public import NcCubic.PaperVanishingRatio
public import StacksFrontier.AlgebraicGeometry.ProjTrivialization.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open Stacks.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {r n : ℕ} (Z : Variety r n) (t : ℤ) (a : Idx r)

abbrev line : Z.scheme.Modules := twistingSheaf Z.grading (t * ((1:ℕ) : ℤ))

def frame {W : Z.scheme.Opens} (ha : W ≤ Z.U a) : Γ(Z.line t,W) :=
  trivializingSection Z.grading (Join.degree Z.ideal a) t ha

theorem frame_res {V W : Z.scheme.Opens} (ha : W ≤ Z.U a) (h : V ≤ W) :
    (Z.line t).presheaf.map (homOfLE h).op (Z.frame t a ha) = Z.frame t a (h.trans ha) := by
  apply Subtype.ext
  funext x
  rfl

theorem frame_value {W : Z.scheme.Opens} (ha : W ≤ Z.U a) (c : Γ(Z.scheme,W)) (x : W) :
    (c • Z.frame t a ha).1 x =
      HomogeneousLocalization.val (c.1 x) * trivializingFun Z.grading t ha x := rfl

theorem fraction_cross {A : Type} [CommRing A] {M : Submonoid A} {a b : A}
    (ha : a ∈ M) (hb : b ∈ M) (p q : ℕ) :
    (Localization.mk b (⟨a,ha⟩ : M))^p * Localization.mk (a^p) ⟨a^q,M.pow_mem ha q⟩ =
      (Localization.mk b (⟨a,ha⟩ : M))^q * Localization.mk (b^p) ⟨b^q,M.pow_mem hb q⟩ := by
  rw [Localization.mk_pow,Localization.mk_pow,Localization.mk_mul,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul,SubmonoidClass.coe_pow]
  ring

set_option maxHeartbeats 500000 in
theorem frame_change (b : Idx r) {W : Z.scheme.Opens} (ha : W ≤ Z.U a) (hb : W ≤ Z.U b) :
    (res ha (Z.ratio a b))^t.toNat • Z.frame t a ha =
      (res ha (Z.ratio a b))^(-t).toNat • Z.frame t b hb := by
  apply Subtype.ext
  funext x
  refine (Z.frame_value t a ha _ x).trans (Eq.trans ?_ (Z.frame_value t b hb _ x).symm)
  change HomogeneousLocalization.val (((Z.ratio a b).1 ⟨x.1,ha x.2⟩)^t.toNat) * _ =
    HomogeneousLocalization.val (((Z.ratio a b).1 ⟨x.1,ha x.2⟩)^(-t).toNat) * _
  rw [val_pow,val_pow]
  erw [Z.ratio_value a b ⟨x.1,ha x.2⟩]
  exact fraction_cross (M := x.1.asHomogeneousIdeal.toIdeal.primeCompl)
    (ha x.2) (hb x.2) _ _

end NcCubic.Paper.LowTwist.Variety
