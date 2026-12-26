/- The linear chart map recovers Jacobi evaluation on genuine functions
in the structure sheaf. In particular its definition is independent of
the choice of polynomial lifts of the arguments. -/
module

public import NcCubic.PaperNonellipticJacobiMap
public import NcCubic.Geometry.HypersurfaceStandardComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Geometry Stacks.ProjectiveChart AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous 3)

theorem chart_jacobi (P : Trivector (n+1)) (i j k l : Fin (n+1)) :
    chartRingEquiv ℂ i (dehomCoeff ℂ i (eulerWedge3 (jq G hG P).val i j k l)) =
      let B := projectiveBracket G P hG i
      let r := ratio ℂ i
      B (r j) (B (r k) (r l)) + B (r k) (B (r l) (r j)) + B (r l) (B (r j) (r k)) := by
  have hu : IsUnit (algebraMap (CubicPolynomial (n+1)) (ChartLocalization i) (X i)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hv : Valid G (jq G hG P).val := (jq G hG P).property
  apply HomogeneousLocalization.val_injective
  apply (hu.pow 4).mul_left_cancel
  rw [clear_denominator i 4 _ (eulerWedge3_isHomogeneous _ hv.degree i j k l)]
  simp only [HomogeneousLocalization.val_add, projectiveBracket_val, projectiveRatio_val]
  exact (ratioJacobi_eulerWedge _ (contraction_skew G P) i j k l).symm

variable {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
  (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
    (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})

def sectionRatio (i j : Fin (n+1)) : Γ(Z,subschemeChart ι i) :=
  projectiveHypersurfaceChartSectionsEquiv ι G hG hideal i
    (Ideal.Quotient.mk _ (ratio ℂ i j))

/-- Every component is the Jacobiator on three chart coordinates in
the actual section ring, expressed in its polynomial quotient coordinates. -/
def chartValues (A : StructureSheafBracket Z) : Values G :=
  fun i j k l =>
    let B := A.bracket (subschemeChart ι i)
    let r := sectionRatio G hG ι hideal i
    (chartQuotientEquiv (d:=3) ι i G hG hideal).symm
      (B (r j) (B (r k) (r l)) + B (r k) (B (r l) (r j)) + B (r l) (B (r j) (r k)))

theorem chart_values_standard (P : Trivector (n+1)) (A : StructureSheafBracket Z)
    (hA : ∀ U a b, A.bracket U a b = (hypersurfaceGlobalBracket ι G P hG hideal).bracket U a b) :
    chartValues G hG ι hideal A = toCharts G (jq G hG P) := by
  funext i j k l
  let e := projectiveHypersurfaceChartSectionsEquiv ι G hG hideal i
  let Q := chartQuotientEquiv (d:=3) ι i G hG hideal
  let p := eulerWedge3 (jq G hG P).val i j k l
  have he : Q (chartMap G i p) =
      e (Ideal.Quotient.mk _ (chartRingEquiv ℂ i (dehomCoeff ℂ i p))) := by
    rw [chartMap_eq]
    change chartPresentation ι i (dehomCoeff ℂ i p) =
      chartPresentation ι i ((chartRingEquiv ℂ i).symm
        (chartRingEquiv ℂ i (dehomCoeff ℂ i p)))
    rw [RingEquiv.symm_apply_apply]
  apply Q.injective
  change Q (Q.symm _) = Q (chartMap G i p)
  rw [RingEquiv.apply_symm_apply, he]
  dsimp only [p,e]
  rw [chart_jacobi]
  simp only [hA, hypersurfaceGlobalBracket_standard, sectionRatio, hypersurfaceSectionBracket_equiv,
    projectiveHypersurfaceBracket_mk, map_add]

end NcCubic.Paper.JacobiRestriction
