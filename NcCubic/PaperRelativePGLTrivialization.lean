/- Each standard coefficient chart trivializes the projectivization
as a product with the multiplicative group. -/
module
public import NcCubic.PaperRelativePGLPatch
public import NcCubic.PaperRelativePGLUnits
public import NcCubic.PaperRelativePGLProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Framing
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V T : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
  (D : Framing a p) (c : CoordinatesLaw D) (d : Coeff N)
include c

theorem weight_exists :
    ∃ w : D.lifted d ⟶ units, ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ D.lifted d),
      (scalePoint T (x ≫ w) : Global T) = D.coefficient d (x ≫ D.liftedInc d) := by
  let b (T : Over Base) [IsAffine T.left] (x : T ⟶ D.lifted d) : T ⟶ units :=
    (scalePoint T).symm (c.unit d T _ (D.lifted_image d x)).unit
  have hb (T : Over Base) [IsAffine T.left] (x : T ⟶ D.lifted d) :
      (scalePoint T (b T x) : Global T) = D.coefficient d (x ≫ D.liftedInc d) := by
    rw [show b T x = (scalePoint T).symm _ from rfl,Equiv.apply_symm_apply,IsUnit.unit_spec]
  have hn (T R : Over Base) [IsAffine T.left] [IsAffine R.left] (i : R ⟶ T) (x : T ⟶ D.lifted d) :
      i ≫ b T x = b R (i ≫ x) := by
    apply (scalePoint R).injective
    apply Units.ext
    rw [scalePoint_comp,hb,hb,Category.assoc i x,c.natural d T R i (x ≫ D.liftedInc d)]
  obtain ⟨w,hw⟩ := of_affine b hn
  exact ⟨w,fun T _ x => by rw [hw,hb]⟩

def weight (c : CoordinatesLaw D) (d : Coeff N) : D.lifted d ⟶ units :=
  (D.weight_exists c d).choose

theorem weight_apply [IsAffine T.left] (x : T ⟶ D.lifted d) :
    (scalePoint T (x ≫ D.weight c d) : Global T) = D.coefficient d (x ≫ D.liftedInc d) :=
  (D.weight_exists c d).choose_spec T x

theorem trivialization :
    IsPullback (D.weight c d).left (p.left ∣_ D.chart d) units.hom (D.patch d).hom := by
  apply product_of_affine (D.weight c d) (D.restrict d)
  intro T _ u y
  obtain ⟨z,hz,hy⟩ := D.prescribe c d y (scalePoint T u)
  have hu : z ≫ D.weight c d = u := (scalePoint T).injective
    (Units.ext ((D.weight_apply c d z).trans hz))
  refine ⟨z,⟨hu,hy⟩,?_⟩
  rintro w ⟨hw,hwy⟩
  exact D.lift_ext c d (by rw [← D.weight_apply c,← D.weight_apply c,hu,hw])
    (hwy.trans hy.symm)

omit c in
theorem chart_iSup : ⨆ d, D.chart d = ⊤ := by
  ext t
  exact iff_of_true (TopologicalSpace.Opens.mem_iSup.mpr (D.cover t)) trivial

theorem smooth : SmoothOfRelativeDimension 1 p.left := by
  have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension 1 : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  apply IsZariskiLocalAtTarget.of_iSup_eq_top D.chart D.chart_iSup
  intro d
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (D.trivialization c d) units_smooth

theorem geometric : GeometricallyIrreducible p.left := by
  have : IsZariskiLocalAtTarget (@GeometricallyIrreducible : MorphismProperty Scheme.{0}) := by
    rw [GeometricallyIrreducible.eq_geometrically]
    infer_instance
  apply IsZariskiLocalAtTarget.of_iSup_eq_top D.chart D.chart_iSup
  intro d
  exact MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
    (D.trivialization c d) units_geometric

end NcCubic.Paper.RelativePGL.Framing
