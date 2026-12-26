/- The two coordinate embeddings commute with the specified structure maps,
and their images are disjoint. -/
module
public import NcCubic.SplitLiftCurve
public import NcCubic.SplitLiftSmooth
public import NcCubic.PaperSupportCoproduct

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open MvPolynomial CategoryTheory AlgebraicGeometry Geometry.CanonicalHypersurface
open CategoryTheory.Limits Stacks.AlgebraicGeometry.ProjPolyChart
open Geometry.ProjectiveCoordinateDerivatives (coordinateOpen)
open Lifting (P Xeq projection aff base)
open Split (Forms Coord T)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g) (s : Fin 2)

theorem projZero_C (n : ℕ) (c : ℂ) :
    ((GradedRing.projZeroRingHom' (polyGrading ℂ n) (C c) : polyGrading ℂ n 0) :
      CubicPolynomial (n+1)) = C c := by
  rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
  exact DirectSum.decompose_of_mem_same _ (C_mem_homogeneousSubmodule_zero _ _ c)

theorem structure_map :
    immersion e hg s ≫ base 5 =
      embedding (g s) (Split.ternary_degree hg s) ≫ base 2 := by
  simp only [immersion,embedding,base,projToSpecCoeff,
    Proj.map_toSpecZero_assoc,← Spec.map_comp]
  refine congrArg (fun φ => Proj.toSpecZero _ ≫ Spec.map φ) ?_
  refine CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext ?_)
  change ellipticMap e hg s (↑(GradedRing.projZeroRingHom' (polyGrading ℂ 5) (C c))) =
    Stacks.HomogeneousIdeal.quotientMk (planeIdeal hg s)
      (↑(GradedRing.projZeroRingHom' (polyGrading ℂ 2) (C c)))
  rw [projZero_C,projZero_C,ellipticMap,GradedRingHom.comp_apply,toPlane_C]

theorem curve_smooth : Smooth (immersion e hg s ≫ base 5) := by
  rw [structure_map]
  exact (hg s).choose_spec.2

theorem other_zero {s t : Fin 2} (h : s ≠ t) (i : Fin 3) :
    ellipticMap e hg t (X (xy e s i)) = 0 := by
  rw [ellipticMap,GradedRingHom.comp_apply,toPlane_X]
  simp [select,xy,h]

theorem off {s t : Fin 2} (h : s ≠ t) (i : Fin 3) (y : curve hg t) :
    immersion e hg t y ∉ coordinateOpen (xy e s i) := by
  change y ∉ Proj.basicOpen _ (ellipticMap e hg t (X (xy e s i)))
  rw [other_zero e hg h,Proj.mem_basicOpen]
  exact not_not.mpr (zero_mem _)

theorem on_axis {s : Fin 2} (y : curve hg s) :
    ∃ i, immersion e hg s y ∈ coordinateOpen (xy e s i) := by
  have h : immersion e hg s y ∈ (⨆ j : Ind, coordinateOpen j) := by
    rw [Lifting.union_charts]; trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  obtain ⟨t,i,rfl⟩ := cases_xy e j
  obtain rfl : t = s := Classical.byContradiction fun hn => off e hg hn i y hj
  exact ⟨i,hj⟩

theorem disjoint : Pairwise fun s t => Disjoint
    (Set.range (immersion e hg s)) (Set.range (immersion e hg t)) := by
  intro s t hst
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ he
  obtain ⟨i,hi⟩ := on_axis e hg y
  exact off e hg hst i z (he ▸ hi)

end NcCubic.Paper.SplitLift
