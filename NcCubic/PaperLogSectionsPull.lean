/- Evaluation on a normalized chart of Proj, with an arbitrary
target ring. This gives an ordinary complex point and infinitesimal
points from the same construction. -/
module
public import NcCubic.PaperLogSectionsAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Geometry.AffineSmoothness (coefficientMap)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Atlas
variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a b : ι)

def chartEquiv : Away 𝒜 (Z.x a) ≃+* Z.R a :=
  (Proj.basicOpenIsoAway 𝒜 _ (Z.degree a) Nat.one_pos).commRingCatIsoToRingEquiv

theorem read_surjective (u : Z.R a) : ∃ (n : ℕ) (g : 𝒜 n), Z.read a g = u := by
  obtain ⟨f,rfl⟩ := (Z.chartEquiv a).surjective u
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective 𝒜 (Z.degree a) f
  exact ⟨n,⟨x,by simpa using hx⟩,rfl⟩

variable {B : Type} [CommRing B] (ρ : A →+* B) (h : ρ (Z.x a) = 1)

include h in
theorem invertible (w : Submonoid.powers (Z.x a)) : IsUnit (ρ w) := by
  obtain ⟨_,n,rfl⟩ := w
  simp [h]

def pull : Z.R a →+* B :=
  (IsLocalization.lift (S := Localization.Away (Z.x a)) (Z.invertible a ρ h)).comp
    ((algebraMap (Away 𝒜 (Z.x a)) (Localization.Away (Z.x a))).comp
      (Z.chartEquiv a).symm.toRingHom)

theorem pull_read {n : ℕ} (g : 𝒜 n) : Z.pull a ρ h (Z.read a g) = ρ g.val := by
  let u := Away.mk 𝒜 (Z.degree a) n g.val (by simp)
  change IsLocalization.lift (Z.invertible a ρ h)
    ((Z.chartEquiv a).symm ((Z.chartEquiv a) u)).val = _
  rw [RingEquiv.symm_apply_apply]
  unfold u
  rw [Away.val_mk,Localization.mk_eq_mk',IsLocalization.lift_mk'_spec]
  simp [h]

variable (f : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of ℂ))
    (k : ℂ →+* 𝒜 0) (hf : f = Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom k))

include hf in
theorem coefficient_global (c : ℂ) :
    coefficientMap f ⊤ c =
      (Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv (k c)) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop =
      CommRingCat.ofHom k ≫ (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
        (Proj.toSpecZero 𝒜).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc,hf]
    simp only [Scheme.Hom.appTop,Scheme.Hom.comp_app,Scheme.Hom.preimage_top]
  have he := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) c
  simp [coefficientMap,Scheme.Hom.appLE,Scheme.Hom.appTop]
  exact he

include hf in
theorem coefficient_read (c : ℂ) : coefficientMap f (Z.U a) c = Z.read a (k c) := by
  have he : coefficientMap f (Z.U a) c =
      (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (le_top : Z.U a ≤ ⊤)).op
        (coefficientMap f ⊤ c) := by
    simp [coefficientMap,Scheme.Hom.appLE]
  rw [he,coefficient_global f k hf]
  apply Subtype.ext
  funext P
  apply HomogeneousLocalization.val_injective
  refine (Stacks.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val
    𝒜 (k c) P.val).trans ?_
  erw [Z.read_value a (k c) P,← Localization.mk_one_eq_algebraMap]
  congr 1
  exact Subtype.ext (pow_zero _).symm

include hf in
theorem pull_coeff (c : ℂ) :
    Z.pull a ρ h (coefficientMap f (Z.U a) c) = ρ (k c).val := by
  rw [Z.coefficient_read a f k hf,pull_read]

end Atlas

end NcCubic.Paper.Log.Sections
