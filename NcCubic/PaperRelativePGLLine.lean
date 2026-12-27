/- The dimension of the affine line over an affine complex scheme.
We identify the product algebra directly. The base may have nilpotents. -/
module
public import NcCubic.PaperRelativePGLUnits
public import NcCubic.PaperRelativeSchemeAffine
public import NcCubic.PaperRelativeDimension
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
open Opposite PrimeSpectrum

abbrev line : Over Base := affine Line

theorem line_smooth : SmoothOfRelativeDimension 1 line.hom := by
  have h : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card Unit) ℂ Line :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ _
  rw [show Nat.card Unit = 1 from by simp] at h
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ Line)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (algebraMap ℂ Line) (by rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]; exact h)

theorem line_geometric : GeometricallyIrreducible line.hom := by
  have : IrreducibleSpace line.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum Line))
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed ℂ _ _

abbrev unitsIncl : units ⟶ line := affineMap (Algebra.algHom ℂ Line UnitsRing)

theorem units_open : IsOpenImmersion unitsIncl.left :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of Line) (MvPolynomial.X ())

theorem line_dimension {W X : Scheme.{0}} {m : W ⟶ Base} [IsAffine W] [LocallyOfFiniteType m]
    {p : X ⟶ W} {q : X ⟶ line.left} (h : IsPullback p q m line.hom) :
    topologicalKrullDim X = topologicalKrullDim W + 1 := by
  let A := Γ(W,⊤)
  let f := specRingHomEquiv ℂ W m
  let : Algebra ℂ A := f.toAlgebra
  let r := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  have hw : W.isoSpec.hom ≫ r = m := by
    have he := (specRingHomEquiv ℂ W).symm_apply_apply m
    change ΓSpec.adjunction.homEquiv W (op (.of _)) (CommRingCat.ofHom f).op = m at he
    erw [Adjunction.homEquiv_unit] at he
    exact he
  have hf : LocallyOfFiniteType r := by
    rw [show r = W.isoSpec.inv ≫ m by rw [← hw,Iso.inv_hom_id_assoc]]
    infer_instance
  have : Algebra.FiniteType ℂ A := by
    rw [← RingHom.finiteType_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ _
  have hp : IsPullback (p ≫ W.isoSpec.hom) q r line.hom :=
    h.of_iso (Iso.refl _) W.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [hw]) (by simp)
  let e := hp.isoPullback ≪≫ pullbackSpecIso ℂ A Line
  rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    W.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (TensorProduct ℂ A Line)) =
    topologicalKrullDim (PrimeSpectrum A) + 1
  rw [topologicalKrullDim_eq_ringKrullDim,topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.algebraTensorAlgEquiv (σ := Unit) ℂ A).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp

end NcCubic.Paper.RelativePGL
