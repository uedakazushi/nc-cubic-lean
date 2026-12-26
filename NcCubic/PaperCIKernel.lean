/- The kernel of the genuine closed-immersion map on a homogeneous
basic open, expressed in terms of a cleared homogeneous numerator. -/
module
public import NcCubic.PaperVanishingVariety
public import NcCubic.Geometry.ProjectiveSectionBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open AlgebraicGeometry LowTwist Geometry MvPolynomial CriticalCover
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n d : ℕ} (Z : Variety r n)

abbrev inc : Z.scheme ⟶ ProjectiveAmbient r := embedding Z.ideal
abbrev Gr (r : ℕ) := homogeneousSubmodule (Idx r) ℂ
abbrev basic (h : S r) := Proj.basicOpen (Gr r) h
abbrev chart (h : S r) := Away (Gr r) h
abbrev pull (h : S r) := ((inc Z).app (basic h)).hom

variable {h : S r} (hh : h.IsHomogeneous d) (hd : 0 < d)

def Clears (x : chart h) (m : ℕ) (a : S r) : Prop :=
  (algebraMap (S r) (Localization.Away h) h)^m * x.val = algebraMap _ _ a

theorem cleared_kernel (x : chart h) (m : ℕ) (a : S r)
    (ha : a.IsHomogeneous (m*d)) (hx : Clears x m a) :
    homogeneousSectionsEquiv hh hd x ∈ RingHom.ker (pull Z h) ↔
      ∃ k : ℕ, h ^ k * a ∈ Z.ideal.toIdeal := by
  have ha' : a ∈ Gr r (m • d) := by rw [smul_eq_mul]; exact ha
  have he : x = Away.mk (Gr r) hh m a ha' := by
    apply HomogeneousLocalization.val_injective
    change x.val = Localization.mk a (⟨h ^ m, ⟨m,rfl⟩⟩ : Submonoid.powers h)
    rw [Localization.mk_eq_mk']
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    simpa only [Clears,Subtype.coe_mk,map_pow,mul_comm] using hx
  rw [he,homogeneousSectionsEquiv_apply]
  exact ProjectiveSpectrum.Proj.chartFraction_mem_ker_app_projMap_quotientMk_iff
    (Gr r) Z.ideal _ hh hd m ⟨a,ha'⟩

theorem Clears.more {x : chart h} {m : ℕ} {a : S r} (hx : Clears x m a) (k : ℕ) :
    Clears x (k+m) (h^k*a) := by
  unfold Clears at *
  rw [pow_add,mul_assoc,hx,map_mul,map_pow]

end NcCubic.Paper.CIJacobian
