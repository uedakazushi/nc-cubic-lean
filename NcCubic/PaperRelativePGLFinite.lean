/- Finiteness and smoothness of the projective presentations.
The projective group has relative dimension N²−1, while the frame
projections have relative dimension one. -/
module
public import NcCubic.PaperRelativePGLTrivialization
public import NcCubic.PaperRelativePGLGeometry
public import NcCubic.PaperRelativePGLSquare
public import NcCubic.PaperRelativeSchemeFinite

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] Family.coeffFintype MvPolynomial.gradedAlgebra
variable {N : ℕ} [NeZero N] (hN : 0 < N) {U : Over Base}

theorem base_smooth_dimension : SmoothOfRelativeDimension 1 (baseMap hN).left :=
  (baseFraming hN).smooth (baseCoordinates hN)
theorem pair_smooth_dimension : SmoothOfRelativeDimension 1 (pairMap hN).left :=
  (pairFraming hN).smooth (pairCoordinates hN)

theorem base_geometric : GeometricallyIrreducible (baseMap hN).left :=
  (baseFraming hN).geometric (baseCoordinates hN)
theorem pair_geometric : GeometricallyIrreducible (pairMap hN).left :=
  (pairFraming hN).geometric (pairCoordinates hN)

include hN in
theorem source_dimension (a : PointAction (object N) U) :
    SmoothOfRelativeDimension (N^2 - 1) a.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (N^2 - 1))
    (action_square (object N) U) (smooth_dimension hN)

theorem source_geometric (a : PointAction (object N) U) :
    GeometricallyIrreducible a.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
    (action_square (object N) U) (geometric N)

theorem projective_lft (N : ℕ) : LocallyOfFiniteType (structureMap N) := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  apply IsZariskiLocalAtSource.of_iSup_eq_top coeffOpen (coeff_cover N)
  intro d
  have he : (coeffOpen d).ι ≫ structureMap N = (coeffIso d).hom ≫ (affine (BaseRing d)).hom := by
    rw [← coeffIncl_structure,coeffIncl,← Category.assoc,← Category.assoc,Iso.hom_inv_id,
      Category.id_comp]
  rw [he]
  have : LocallyOfFiniteType (affine (BaseRing d)).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (BaseRing d))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  infer_instance

include hN in
theorem cubics_finite : FiniteBase (Cubics N) := by
  have := projective_lft N
  have := base_geometric hN
  have : TopologicalSpace.NoetherianSpace (BaseSpace hN).left := by
    have : TopologicalSpace.NoetherianSpace (CoeffSpace N).left :=
      inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (CoefficientRing N)))
    exact inferInstanceAs (TopologicalSpace.NoetherianSpace ((smoothOpen hN).1))
  have : TopologicalSpace.NoetherianSpace (Cubics N).left :=
    TopologicalSpace.noetherianSpace_of_surjective (baseMap hN).left
      (baseMap hN).left.continuous (baseMap hN).left.surjective
  change LocallyOfFiniteType ((smoothProjective N).ι ≫ structureMap N) ∧ _
  exact ⟨inferInstance,inferInstance⟩

theorem forget_affine (N : ℕ) : IsAffineHom (forgetPairs N).left :=
  Incidence.smoothProjection_affine _
theorem forget_finite (N : ℕ) : LocallyOfFinitePresentation (forgetPairs N).left :=
  Incidence.smoothProjection_finite _

include hN in
theorem pairs_finite : FiniteBase (Pairs N) := by
  have := forget_affine N
  have := forget_finite N
  exact (cubics_finite hN).of_morphism (f := forgetPairs N) inferInstance inferInstance

theorem arrows_finite (a : PointAction (object N) U) (h : FiniteBase U) :
    FiniteBase a.groupoid.arrows := by
  obtain ⟨hl,hq⟩ := finite_hom N
  exact h.of_morphism (f := a.groupoid.source)
    (MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (action_square (object N) U) hl)
    (MorphismProperty.of_isPullback (P := @QuasiCompact) (action_square (object N) U) hq)

end NcCubic.Paper.RelativePGL
