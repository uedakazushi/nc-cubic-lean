/- The coefficient charts identify the actual standard opens of
projective coefficient space, with the indicated affine coordinates. -/
module
public import NcCubic.PaperFamilyPoints
public import NcCubic.PaperThickeningChart
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (d : Coeff N)

abbrev coeffGrading (N : ℕ) := homogeneousSubmodule (Coeff N) ℂ
abbrev projective (N : ℕ) : Scheme := AlgebraicGeometry.Proj (coeffGrading N)

theorem coeff_degree : X d ∈ coeffGrading N 1 :=
  (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℂ d)

abbrev coeffOpen := Proj.basicOpen (coeffGrading N) (X d)

theorem coeff_cover (N : ℕ) : ⨆ d : Coeff N, coeffOpen d = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  exact (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hd _ hf =>
    Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hf

def restrictCoeffs : CoefficientRing N →+* BaseRing d := eval₂Hom C (chartCoordinates d)
def includeCoeffs : BaseRing d →+* CoefficientRing N := rename Subtype.val |>.toRingHom

theorem restrict_X (e : Coeff N) : restrictCoeffs d (X e) = chartCoordinates d e :=
  eval₂Hom_X' _ _ _

theorem restrict_include : (restrictCoeffs d).comp (includeCoeffs d) = RingHom.id _ := by
  ext e
  · simp [includeCoeffs,restrictCoeffs]
  · simp [includeCoeffs,restrictCoeffs,chartCoordinates,e.property]

theorem restrict_form : map (restrictCoeffs d) (genericForm N) = chartForm d := by
  rw [genericForm,map_ofCoeffs]
  exact congrArg ofCoeffs (funext (restrict_X d))

abbrev coeffSliceIdeal := Ideal.span ({X d - 1} : Set (CoefficientRing N))

theorem restrict_lifts : coeffSliceIdeal d ≤ RingHom.ker (restrictCoeffs d) := by
  rw [coeffSliceIdeal,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_sub,restrict_X,map_one]
  simp [chartCoordinates]

theorem include_restrict :
    (Ideal.Quotient.mk (coeffSliceIdeal d)).comp ((includeCoeffs d).comp (restrictCoeffs d)) =
      Ideal.Quotient.mk (coeffSliceIdeal d) := by
  ext e
  · simp [includeCoeffs,restrictCoeffs]
  · by_cases h : e = d
    · subst e
      simp [restrict_X,chartCoordinates]
      exact (DegreeOneChart.quotient_one (X d : CoefficientRing N)).symm
    · simp [includeCoeffs,restrictCoeffs,chartCoordinates,h]

def coeffSliceEquiv : CoefficientRing N ⧸ coeffSliceIdeal d ≃+* BaseRing d where
  toFun := Ideal.Quotient.lift _ (restrictCoeffs d)
    (fun _ h => RingHom.mem_ker.mp (restrict_lifts d h))
  invFun := (Ideal.Quotient.mk (coeffSliceIdeal d)).comp (includeCoeffs d)
  left_inv x := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (include_restrict d) p
  right_inv p := DFunLike.congr_fun (restrict_include d) p
  map_mul' := map_mul _
  map_add' := map_add _

abbrev CoeffAway := HomogeneousLocalization.Away (coeffGrading N) (X d)

def coeffEquiv : CoeffAway d ≃+* BaseRing d :=
  (DegreeOneChart.chartEquiv _ (coeff_degree d)).trans (coeffSliceEquiv d)

theorem coeffEquiv_dehom (p : CoefficientRing N) :
    coeffEquiv d (DegreeOneChart.dehom _ (coeff_degree d) p) = restrictCoeffs d p := by
  rw [coeffEquiv,RingEquiv.trans_apply,DegreeOneChart.chartEquiv_dehom]
  rfl

def coeffIso : (coeffOpen d).toScheme ≅ Spec (CommRingCat.of (BaseRing d)) :=
  Proj.basicOpenIsoSpec _ _ (coeff_degree d) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (coeffEquiv d).symm.toCommRingCatIso.op

def coeffIncl : Spec (CommRingCat.of (BaseRing d)) ⟶ projective N :=
  (coeffIso d).inv ≫ (coeffOpen d).ι

instance : IsOpenImmersion (coeffIncl d) := by unfold coeffIncl; infer_instance

end NcCubic.Paper.Family
