/- Homogeneous fractions on degree-one charts of a projective
spectrum. The right sides describe the actual sections at every point,
so the identities hold without reducedness assumptions. -/
module
public import NcCubic.PaperVanishingRatio

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open LowTwist.Variety (res)
set_option backward.isDefEq.respectTransparency false

structure Atlas {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (ι : Type) where
  x : ι → A
  degree : ∀ a, x a ∈ 𝒜 1
  cover : ⨆ a, Proj.basicOpen 𝒜 (x a) = ⊤

namespace Atlas
variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a b : ι)

abbrev U := Proj.basicOpen 𝒜 (Z.x a)
abbrev R := Γ(AlgebraicGeometry.Proj 𝒜,Z.U a)
abbrev overlap := Z.U a ⊓ Z.U b
abbrev left : Z.overlap a b ≤ Z.U a := inf_le_left
abbrev right : Z.overlap a b ≤ Z.U b := inf_le_right

theorem affine : IsAffineOpen (Z.U a) :=
  Proj.isAffineOpen_basicOpen _ _ (Z.degree a) Nat.one_pos

theorem affine_inter : IsAffineOpen (Z.overlap a b) := by
  rw [overlap,U,U,← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen _ _ (SetLike.mul_mem_graded (Z.degree a) (Z.degree b)) (by decide)

def read {n : ℕ} (f : 𝒜 n) : Z.R a :=
  (Proj.awayToSection 𝒜 (Z.x a)).hom
    (Away.mk 𝒜 (Z.degree a) n f.val (by simp))

theorem read_value {n : ℕ} (f : 𝒜 n) (P : ProjectiveSpectrum.basicOpen 𝒜 (Z.x a)) :
    HomogeneousLocalization.val ((Z.read a f).1 P) =
      Localization.mk f.val
        (⟨Z.x a ^ n,P.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem P.2 n⟩ :
          P.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
  refine (ProjectiveSpectrum.Proj.awayToSection_apply _ _ _ P).trans ?_
  rw [Away.val_mk,Localization.mk_eq_mk',IsLocalization.map_mk',← Localization.mk_eq_mk']
  rfl

def ratio : Z.R a := Z.read a ⟨Z.x b,Z.degree b⟩

theorem ratio_value (P : ProjectiveSpectrum.basicOpen 𝒜 (Z.x a)) :
    HomogeneousLocalization.val ((Z.ratio a b).1 P) =
      Localization.mk (Z.x b)
        (⟨Z.x a,P.2⟩ : P.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
  rw [ratio,read_value]
  congr 1
  exact Subtype.ext (pow_one _)

variable {W : (AlgebraicGeometry.Proj 𝒜).Opens} (ha : W ≤ Z.U a) (hb : W ≤ Z.U b)

theorem ratio_inverse :
    res ha (Z.ratio a b) * res hb (Z.ratio b a) = 1 := by
  apply Subtype.ext
  funext P
  apply HomogeneousLocalization.val_injective
  change HomogeneousLocalization.val ((Z.ratio a b).1 ⟨P.1,ha P.2⟩ *
    (Z.ratio b a).1 ⟨P.1,hb P.2⟩) = HomogeneousLocalization.val 1
  rw [val_mul,val_one]
  erw [Z.ratio_value a b ⟨P.1,ha P.2⟩,Z.ratio_value b a ⟨P.1,hb P.2⟩,
    Localization.mk_mul,← Localization.mk_one]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm]))

theorem read_scale {n : ℕ} (f : 𝒜 n) :
    res ha (Z.read a f) = res ha (Z.ratio a b) ^ n * res hb (Z.read b f) := by
  apply Subtype.ext
  funext P
  apply HomogeneousLocalization.val_injective
  change HomogeneousLocalization.val ((Z.read a f).1 ⟨P.1,ha P.2⟩) =
    HomogeneousLocalization.val (((Z.ratio a b).1 ⟨P.1,ha P.2⟩)^n *
      (Z.read b f).1 ⟨P.1,hb P.2⟩)
  rw [val_mul,val_pow]
  erw [Z.read_value a f ⟨P.1,ha P.2⟩,Z.ratio_value a b ⟨P.1,ha P.2⟩,
    Z.read_value b f ⟨P.1,hb P.2⟩,Localization.mk_pow,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul,SubmonoidClass.coe_pow]
  ring

end Atlas

end NcCubic.Paper.Log.Sections
