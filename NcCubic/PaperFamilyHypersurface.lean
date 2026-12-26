/- The chart algebras of the family are the standard affine opens of
the actual projective hypersurface, with the same coordinate ratios. -/
module
public import NcCubic.PaperFamilyChart
public import NcCubic.PaperThickeningChart
public import NcCubic.Geometry.CanonicalHypersurface
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial AlgebraicGeometry CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
open Geometry.CanonicalHypersurface (equationIdeal grading scheme embedding)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ} {A : Type} [CommRing A] (F : Equation N A)

abbrev coneIdeal := equationIdeal F.form F.homogeneous
abbrev hypersurface := scheme F.form F.homogeneous
abbrev coordinate (i : Fin N) := Ideal.Quotient.mk F.coneIdeal.toIdeal (X i)

theorem coordinate_degree (i : Fin N) :
    F.coordinate i ∈ quotientGrading F.coneIdeal 1 :=
  GradedRingHom.map_mem (quotientMk F.coneIdeal)
    ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _))

abbrev standardOpen (i : Fin N) :=
  Proj.basicOpen (quotientGrading F.coneIdeal) (F.coordinate i)

theorem standardOpen_cover (x : F.hypersurface) : ∃ i : Fin N, x ∈ F.standardOpen i := by
  by_contra! hn
  let p := embedding F.form F.homogeneous x
  have hx : Ideal.span (Set.range X) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro i
    by_contra hi
    exact hn i ((Proj.mem_basicOpen _ _ _).mpr hi)
  apply p.not_irrelevant_le
  exact ((HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hd _ hf =>
    hx (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hf))

theorem chart_ideal_eq (i : Fin N) :
    F.coneIdeal.toIdeal ⊔ Ideal.span {X i - 1} = F.chartIdeal i := by
  change Ideal.span {F.form} ⊔ Ideal.span {X i - 1} = _
  rw [← Ideal.span_union,Set.singleton_union]
  rfl

abbrev AwayRing (i : Fin N) :=
  HomogeneousLocalization.Away (quotientGrading F.coneIdeal) (F.coordinate i)

def chart_equiv (i : Fin N) : F.AwayRing i ≃+* F.Chart i :=
  (DegreeOneChart.quotientEquiv F.coneIdeal.toIdeal (quotientGrading F.coneIdeal)
    (t := X i) (F.coordinate_degree i)).trans (Ideal.quotEquivOfEq (F.chart_ideal_eq i))

theorem chart_equiv_dehom (i : Fin N) (p : Form N A) :
    F.chart_equiv i (DegreeOneChart.dehom (quotientGrading F.coneIdeal)
      (F.coordinate_degree i) (Ideal.Quotient.mk _ p)) = F.chart i p := by
  unfold chart_equiv
  rw [RingEquiv.trans_apply,DegreeOneChart.quotientEquiv_dehom,Ideal.quotEquivOfEq_mk]
  rfl

def standardOpen_iso (i : Fin N) :
    (F.standardOpen i).toScheme ≅ Spec (CommRingCat.of (F.Chart i)) :=
  Proj.basicOpenIsoSpec _ _ (F.coordinate_degree _) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (F.chart_equiv i).symm.toCommRingCatIso.op

end NcCubic.Paper.Family.Equation
