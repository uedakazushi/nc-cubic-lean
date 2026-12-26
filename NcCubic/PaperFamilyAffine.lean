/- Affine morphisms and the closed immersion in the total bundle,
also after restricting to the smooth open. -/
module
public import NcCubic.PaperFamilyAtlas
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial AlgebraicGeometry CategoryTheory
variable {N : ℕ} {A : Type*} [CommRing A]

def projection (F : Form N A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (ChartAlgebra F)))

def bundleProjection (N : ℕ) (A : Type*) [CommRing A] :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Parameters N A)))

def immersion (F : Form N A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (universalIdeal F)))

theorem immersion_projection (F : Form N A) :
    immersion F ≫ bundleProjection N A = projection F := by
  rw [immersion,bundleProjection,projection,← Spec.map_comp]
  rfl

instance projection_affine (F : Form N A) : IsAffineHom (projection F) := by
  unfold projection
  infer_instance

instance projection_finite (F : Form N A) : LocallyOfFinitePresentation (projection F) :=
  (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (RingHom.finitePresentation_algebraMap.mpr (chart_finite F))

instance immersion_closed (F : Form N A) : IsClosedImmersion (immersion F) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

variable (d : Coeff N)
def smoothChart : (Spec (CommRingCat.of (BaseRing d))).Opens := ⟨chartOpen d,chart_open d⟩

def restrictProjection := (projection (chartForm d)) ∣_ smoothChart d
def restrictBundle := (bundleProjection N (BaseRing d)) ∣_ smoothChart d
def restrictImmersion :=
  (immersion (chartForm d)) ∣_ (bundleProjection N (BaseRing d) ⁻¹ᵁ smoothChart d)

theorem restrict_of_affine {X Y : Scheme} (f : X ⟶ Y) [hf : IsAffineHom f] (U : Y.Opens) :
    IsAffineHom (f ∣_ U) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_morphismRestrict f U).flip hf

theorem restrict_affine : IsAffineHom (restrictProjection d) :=
  restrict_of_affine (projection (chartForm d)) (smoothChart d)

theorem restrict_finite : LocallyOfFinitePresentation (restrictProjection d) := by
  unfold restrictProjection
  infer_instance

theorem restrict_closed : IsClosedImmersion (restrictImmersion d) := by
  unfold restrictImmersion
  infer_instance

end NcCubic.Paper.Family
