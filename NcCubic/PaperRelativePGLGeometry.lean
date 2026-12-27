/- PGL is smooth, geometrically irreducible and of dimension N²−1. -/
module
public import NcCubic.PaperRelativePGLScheme
public import NcCubic.PaperRelativePGLDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open PrimeSpectrum AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme
variable {N : ℕ}

theorem smooth_dimension (hN : 0 < N) :
    SmoothOfRelativeDimension (N^2 - 1) (object N).hom := by
  change SmoothOfRelativeDimension (N^2 - 1)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RingOf N))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (N^2 - 1))]
  exact locally_standard hN

theorem smooth_hom (hN : 0 < N) : Smooth (object N).hom := by
  have := smooth_dimension hN
  exact SmoothOfRelativeDimension.smooth (N^2 - 1) _

theorem finite_hom (N : ℕ) : LocallyOfFiniteType (object N).hom ∧
    QuasiCompact (object N).hom := by
  have : LocallyOfFiniteType (object N).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr (finiteType N))
  have : IsAffineHom (object N).hom := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RingOf N))))
    infer_instance
  exact ⟨inferInstance,inferInstance⟩

theorem irreducible (N : ℕ) : IrreducibleSpace (object N).left :=
  inferInstanceAs (IrreducibleSpace (PrimeSpectrum (RingOf N)))

theorem geometric (N : ℕ) : GeometricallyIrreducible (object N).hom := by
  have := irreducible N
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed ℂ _ _

theorem object_dimension (hN : 0 < N) :
    topologicalKrullDim (object N).left = (N^2 - 1 : ℕ) :=
  (topologicalKrullDim_eq_ringKrullDim (RingOf N)).trans (dimension hN)

end NcCubic.Paper.RelativePGL
