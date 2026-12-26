/- Projection of the actual incidence scheme to projective space,
with algebra of each standard affine open. -/
module
public import NcCubic.PaperFamilyIncidenceSlice
public import NcCubic.PaperCoverFlat
public import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Quotient

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.gradedAlgebra

def embed (N : ℕ) : coeffGrading N →+*ᵍ grading N where
  toRingHom := MvPolynomial.map C
  map_mem hx := MvPolynomial.IsHomogeneous.map hx C

theorem irrelevant_embed (N : ℕ) : HomogeneousIdeal.irrelevant (grading N) ≤
    (HomogeneousIdeal.irrelevant (coeffGrading N)).map (embed N) := by
  refine Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span _ _ _
    (fun d hd g hg => ?_)
  refine Ideal.span_mono ?_ (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hg)
  rintro _ ⟨e,rfl⟩
  exact ⟨X e,Set.mem_biUnion (Set.mem_Ioi.mpr Nat.zero_lt_one) (coeff_degree e),map_X _ _⟩

variable {N : ℕ} (J : Ideal (MatrixRing N))

abbrev parameters : coeffGrading N →+*ᵍ quotientGrading (ideal J) :=
  (quotientMk (ideal J)).comp (embed N)

theorem irrelevant_parameters : HomogeneousIdeal.irrelevant (quotientGrading (ideal J)) ≤
    (HomogeneousIdeal.irrelevant (coeffGrading N)).map (parameters J) :=
  HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_embed N)
    (Proj.irrelevant_le_map_of_surjective _ (Stacks.HomogeneousIdeal.surjective_quotientMk _))

abbrev space : Scheme := AlgebraicGeometry.Proj (quotientGrading (ideal J))

def project : space J ⟶ projective N := Proj.map (parameters J) (irrelevant_parameters J)

variable (d : Coeff N)
abbrev coord := Ideal.Quotient.mk (ideal J).toIdeal (embed N (X d))
abbrev chart := Proj.basicOpen (quotientGrading (ideal J)) (coord J d)

theorem preimage : project J ⁻¹ᵁ coeffOpen d = chart J d := rfl

theorem coord_degree : coord J d ∈ quotientGrading (ideal J) 1 :=
  GradedRingHom.map_mem (parameters J) (coeff_degree d)

abbrev ChartAway := Away (quotientGrading (ideal J)) (coord J d)
abbrev ChartTarget := LocalRing d ⧸ J.map (matrixEval d)

theorem slice_eq : (ideal J).toIdeal ⊔ Ideal.span {embed N (X d) - 1} = sliceIdeal J d := by
  change (ideal J).toIdeal ⊔ Ideal.span {MvPolynomial.map C (X d) - 1} = _
  rw [map_X]

def chartEquiv : ChartAway J d ≃+* ChartTarget J d :=
  (DegreeOneChart.quotientEquiv (ideal J).toIdeal (quotientGrading (ideal J))
    (t := embed N (X d)) (coord_degree J d)).trans
    ((Ideal.quotEquivOfEq (slice_eq J d)).trans (sliceEquiv J d))

theorem chartEquiv_dehom (p : Ambient N) :
    chartEquiv J d (DegreeOneChart.dehom _ (coord_degree J d) (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (restrict d p) := by
  rw [chartEquiv,RingEquiv.trans_apply,DegreeOneChart.quotientEquiv_dehom,RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk]
  rfl

theorem restrict_embed :
    (restrict d).comp (embed N).toRingHom = C.comp (restrictCoeffs d) := by
  change (restrict d).comp (MvPolynomial.map C) = _
  ext e
  · simp [restrict,matrixEval,restrictCoeffs]
  · simp [restrict,restrictCoeffs]

def localMap : BaseRing d →+* ChartTarget J d :=
  (Ideal.Quotient.mk _).comp C

theorem chartEquiv_map (p : CoeffAway d) :
    chartEquiv J d (Away.map (parameters J) (X d) p) = localMap J d (coeffEquiv d p) := by
  obtain ⟨q,rfl⟩ := DegreeOneChart.dehom_surjective _ (coeff_degree d) p
  rw [CriticalCover.dehom_natural,coeffEquiv_dehom]
  change chartEquiv J d (DegreeOneChart.dehom _ (coord_degree J d)
    (Ideal.Quotient.mk _ (embed N q))) = _
  rw [chartEquiv_dehom]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (restrict_embed d) q)

end NcCubic.Paper.Family.Incidence
