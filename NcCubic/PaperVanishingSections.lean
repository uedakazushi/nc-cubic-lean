/- The actual sections of the structure sheaf on each standard open
are the normalized polynomial quotient, over the given coefficient field. -/
module

public import NcCubic.PaperVanishingRank
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.StructureMorphism
public import NcCubic.Geometry.AffineSmoothness

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Stacks.HomogeneousIdeal (quotientGrading)
open ResidualZero (coeff coeffAway structureMap chartEquiv chartEquiv_coeff)
open Geometry.AffineSmoothness (coefficientMap)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n : ℕ} (Z : Variety r n) (a : Idx r)

abbrev U : Z.scheme.Opens := Join.chart Z.ideal a
abbrev R := Γ(Z.scheme,Z.U a)
abbrev coordinate := Join.coordinate Z.ideal a
abbrev grading := quotientGrading Z.ideal

theorem affine : IsAffineOpen (Z.U a) :=
  Proj.isAffineOpen_basicOpen _ _ (Join.degree Z.ideal a) Nat.one_pos

theorem cover : ⨆ a, Z.U a = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (ResidualZero.spans Z.ideal)

theorem affine_inter (b : Idx r) : IsAffineOpen (Z.U a ⊓ Z.U b) := by
  change IsAffineOpen (Proj.basicOpen Z.grading (Z.coordinate a) ⊓
    Proj.basicOpen Z.grading (Z.coordinate b))
  rw [← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen _ _
    (SetLike.mul_mem_graded (Join.degree Z.ideal a) (Join.degree Z.ideal b)) (by decide)

def gammaEquiv : Z.away a ≃+* Z.R a :=
  (Proj.basicOpenIsoAway Z.grading _ (Join.degree Z.ideal a) Nat.one_pos).commRingCatIsoToRingEquiv

theorem proj_coeff_global (z : ℂ) :
    coefficientMap Z.proj ⊤ z =
      (Proj.toSpecZero Z.grading).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (Z.grading 0))).inv (coeff Z.ideal z)) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Z.proj.appTop =
      CommRingCat.ofHom (coeff Z.ideal) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Z.grading 0))).inv ≫
          (Proj.toSpecZero Z.grading).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc,proj,structureMap]
    simp only [Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Hom.preimage_top]
  have he := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) z
  simp [coefficientMap,Scheme.Hom.appLE,Scheme.Hom.appTop]
  exact he

theorem gamma_coeff (z : ℂ) :
    Z.gammaEquiv a (coeffAway Z.ideal a z) = coefficientMap Z.proj (Z.U a) z := by
  have he : coefficientMap Z.proj (Z.U a) z =
      Z.scheme.presheaf.map (homOfLE (le_top : Z.U a ≤ ⊤)).op
        (coefficientMap Z.proj ⊤ z) := by
    simp [coefficientMap,Scheme.Hom.appLE]
    rfl
  rw [he,Z.proj_coeff_global]
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  refine (ProjectiveSpectrum.Proj.awayToSection_apply Z.grading (Z.coordinate a)
    (coeffAway Z.ideal a z) x).trans ?_
  rw [show (coeffAway Z.ideal a z).val = algebraMap _
    (Localization (Submonoid.powers (Z.coordinate a))) (coeff Z.ideal z).val from by
      rw [← Localization.mk_one_eq_algebraMap]; rfl,
    IsLocalization.map_eq]
  exact (Stacks.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val
    Z.grading (coeff Z.ideal z) x.val).symm

def normEquiv : Z.A a ≃+* Z.R a :=
  (chartEquiv Z.ideal a).symm.trans (Z.gammaEquiv a)

theorem norm_coeff (z : ℂ) :
    Z.normEquiv a (algebraMap ℂ (Z.A a) z) = coefficientMap Z.proj (Z.U a) z := by
  have h := DFunLike.congr_fun (chartEquiv_coeff Z.ideal a) z
  change chartEquiv Z.ideal a (coeffAway Z.ideal a z) = _ at h
  rw [← h,normEquiv,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,Z.gamma_coeff]

def sectionsMap : S r →+* Z.R a :=
  (Z.normEquiv a).toRingHom.comp (Ideal.Quotient.mk (ResidualZero.slice Z.ideal a))

theorem sections_surjective : Function.Surjective (Z.sectionsMap a) :=
  (Z.normEquiv a).surjective.comp Ideal.Quotient.mk_surjective

theorem sections_coeff (z : ℂ) :
    Z.sectionsMap a (C z) = coefficientMap Z.proj (Z.U a) z := Z.norm_coeff a z

theorem sections_ker : RingHom.ker (Z.sectionsMap a) = ResidualZero.slice Z.ideal a := by
  ext f
  rw [RingHom.mem_ker,sectionsMap,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

end NcCubic.Paper.LowTwist.Variety
