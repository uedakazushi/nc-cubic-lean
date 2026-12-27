/- The multiplicative coordinate recording the scale of a cubic.
Its representing scheme is smooth of relative dimension one. -/
module
public import NcCubic.PaperRelativeGroupYoneda
public import NcCubic.PaperRelativeSchemeSmooth

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme MvPolynomial
open Algebra

abbrev Line := MvPolynomial Unit ℂ
abbrev UnitsRing := Localization.Away (X () : Line)
abbrev units : Over Base := affine UnitsRing

def linePoints (A : Type) [CommRing A] [Algebra ℂ A] : (Line →ₐ[ℂ] A) ≃ A where
  toFun f := f (X ())
  invFun a := aeval (fun _ => a)
  left_inv f := by ext i; simp [Subsingleton.elim i ()]
  right_inv _ := aeval_X _ _

def unitPoints (A : Type) [CommRing A] [Algebra ℂ A] : (UnitsRing →ₐ[ℂ] A) ≃ Aˣ :=
  ((RelativeGroup.away (X () : Line) A).trans
    ((linePoints A).subtypeEquiv (p := fun f => IsUnit (f (X ())))
      (q := IsUnit) (fun _ => Iff.rfl))).trans
      { toFun := fun a => a.property.unit
        invFun := fun a => ⟨(a : A),a.isUnit⟩
        left_inv := fun a => Subtype.ext a.property.unit_spec
        right_inv := fun a => a.isUnit.unit_of_val_units }

def scalePoint (T : Over Base) : (T ⟶ units) ≃ (Global T)ˣ :=
  (hom UnitsRing T).trans (unitPoints _)

theorem scalePoint_comp {S T : Over Base} (f : S ⟶ T) (x : T ⟶ units) :
    (scalePoint S (f ≫ x) : Global S) = pull f (scalePoint T x) := by
  change ((unitPoints _) (hom UnitsRing S (f ≫ x)) : Global S) = _
  rw [RelativeScheme.hom_comp]
  rfl

theorem units_smooth : SmoothOfRelativeDimension 1 units.hom := by
  have : IsStandardSmoothOfRelativeDimension (Nat.card Unit) ℂ Line :=
    IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ _
  have : IsStandardSmoothOfRelativeDimension 0 Line UnitsRing :=
    IsStandardSmoothOfRelativeDimension.localization_away (X () : Line)
  have h : IsStandardSmoothOfRelativeDimension (0 + Nat.card Unit) ℂ UnitsRing :=
    IsStandardSmoothOfRelativeDimension.trans _ 0 ℂ Line UnitsRing
  rw [show 0 + Nat.card Unit = 1 from by simp] at h
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ UnitsRing)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso (algebraMap ℂ UnitsRing) (by rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]; exact h)

theorem units_geometric : GeometricallyIrreducible units.hom := by
  have : IsDomain UnitsRing := Localization.Away.isDomain (X_ne_zero (R := ℂ) ())
  have : IrreducibleSpace units.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum UnitsRing))
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed ℂ _ _

end NcCubic.Paper.RelativePGL
