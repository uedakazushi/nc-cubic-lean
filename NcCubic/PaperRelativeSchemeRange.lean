/- A test scheme lands in an open of an affine scheme iff every
residue-field test does. For affine test objects its image is the
image on spectra of the associated algebra map. -/
module
public import NcCubic.PaperRelativeSchemeSections
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory Opposite SchemeOrbit
variable {A : Type} [CommRing A] [Algebra ℂ A] {T : Over Base}

theorem left_eq (x : T ⟶ affine A) :
    x.left = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (hom A T x).toRingHom) := by
  have h := (specRingHomEquiv A T.left).symm_apply_apply x.left
  change ΓSpec.adjunction.homEquiv T.left (op (.of A))
    (CommRingCat.ofHom (hom A T x).toRingHom).op = x.left at h
  erw [Adjunction.homEquiv_unit] at h
  exact h.symm

theorem range_eq [IsAffine T.left] (x : T ⟶ affine A) :
    Set.range x.left = Set.range (PrimeSpectrum.comap (hom A T x).toRingHom) := by
  rw [left_eq x]
  exact T.left.toSpecΓ.surjective.range_comp (PrimeSpectrum.comap (hom A T x).toRingHom)

def residue (T : Over Base) (t : T.left) : Over Base :=
  Over.mk (T.left.fromSpecResidueField t ≫ T.hom)

def atResidue (T : Over Base) (t : T.left) : residue T t ⟶ T :=
  Over.homMk (T.left.fromSpecResidueField t) rfl

theorem residue_affine (t : T.left) : IsAffine (residue T t).left :=
  inferInstanceAs (IsAffine (Spec (T.left.residueField t)))

theorem residue_local (t : T.left) : IsLocalRing (Global (residue T t)) :=
  (Scheme.ΓSpecIso (T.left.residueField t)).symm.commRingCatIsoToRingEquiv.isLocalRing

theorem range_residue {Y : Over Base} (f : T ⟶ Y) (t : T.left) :
    Set.range ((atResidue T t ≫ f).left) = {f.left t} := by
  rw [Over.comp_left]
  change Set.range (f.left ∘ T.left.fromSpecResidueField t) = _
  rw [Set.range_comp,Scheme.range_fromSpecResidueField,Set.image_singleton]

end NcCubic.Paper.RelativeScheme
