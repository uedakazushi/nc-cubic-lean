/- The projection is globally affine and locally of finite presentation,
before and after restriction to the smooth cubic locus. -/
module
public import NcCubic.PaperFamilyIncidenceProj
public import NcCubic.PaperFamilyArrow
public import NcCubic.PaperFamilyMatrixBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.gradedAlgebra coeffFintype

variable {N : ℕ} (J : Ideal (MatrixRing N)) (d : Coeff N)

def chartIso :
    (project J ⁻¹ᵁ coeffOpen d).toScheme ≅ Spec (CommRingCat.of (ChartTarget J d)) :=
  Proj.basicOpenIsoSpec _ _ (coord_degree J d) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (chartEquiv J d).symm.toCommRingCatIso.op

set_option backward.isDefEq.respectTransparency false in
theorem project_restrict :
    project J ∣_ coeffOpen d =
      (chartIso J d).hom ≫ Spec.map (CommRingCat.ofHom (localMap J d)) ≫ (coeffIso d).inv := by
  have he := projMap_restrict (parameters J) (irrelevant_parameters J) (coeff_degree d)
  rw [ringEquiv_square (parameters J) (coeffEquiv d) (chartEquiv J d) (localMap J d)
    (chartEquiv_map J d)] at he
  simp only [chartIso,coeffIso,Iso.trans_hom,Iso.trans_inv,Category.assoc]
  exact he

theorem localMap_finite : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (localMap J d))) := by
  have h : Algebra.FinitePresentation (BaseRing d) (LocalRing d) :=
    Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  have hf : (J.map (matrixEval d)).FG := IsNoetherian.noetherian _
  have ht : Algebra.FinitePresentation (BaseRing d) (ChartTarget J d) :=
    Algebra.FinitePresentation.quotient hf
  exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (RingHom.finitePresentation_algebraMap.mpr ht)

instance project_affine : IsAffineHom (project J) := by
  have : IsZariskiLocalAtTarget @IsAffineHom.{0} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsAffineHom) coeffOpen (coeff_cover N)).mpr
  intro e
  rw [project_restrict]
  infer_instance

instance project_finite : LocallyOfFinitePresentation (project J) := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FinitePresentation)
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
    coeffOpen (coeff_cover N)).mpr
  intro e
  rw [project_restrict]
  have := localMap_finite J e
  infer_instance

def smoothProjection := project J ∣_ smoothProjective N

instance smoothProjection_affine : IsAffineHom (smoothProjection J) :=
  restrict_of_affine _ _

instance smoothProjection_finite : LocallyOfFinitePresentation (smoothProjection J) := by
  unfold smoothProjection
  infer_instance

end NcCubic.Paper.Family.Incidence
