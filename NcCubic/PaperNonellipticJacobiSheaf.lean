/- Equality of the polynomial ideal with the ideal of the full
Schouten operation on the actual structure sheaf, including all
scalar equations and without passing to radicals. -/
module

public import NcCubic.PaperNonellipticJacobiIdeal
public import NcCubic.PaperNonellipticTriderivations
public import NcCubic.Geometry.ChartComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Geometry Stacks.ProjectiveChart AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})
local notation "f" => ι ≫ projToSpecCoeff ℂ n

theorem presentation_X (i : Fin (n+1)) (j : Fin n) :
    chartPresentation ι i (X j) = sectionRatio G hG ι hideal i (i.succAbove j) := by
  have hX : chartRingEquiv ℂ i (X j) = ratio ℂ i (i.succAbove j) := by
    change chartHom ℂ i (MvPolynomial.map (degreeZeroEquiv ℂ n).symm.toRingHom (X j)) = _
    rw [MvPolynomial.map_X]
    exact MvPolynomial.aeval_X _ _
  rw [sectionRatio, ← hX]
  change _ = chartPresentation ι i ((chartRingEquiv ℂ i).symm (chartRingEquiv ℂ i (X j)))
  rw [RingEquiv.symm_apply_apply]

/-- Restrict a relative operation to the ratio generators of all charts. -/
def testCharts : triderivations f →ₗ[ℂ] Values G where
  toFun T := fun i j k l =>
    let r := sectionRatio G hG ι hideal i
    (chartQuotientEquiv (d:=3) ι i G hG hideal).symm
      (evaluate f T.val _ (r j) (r k) (r l))
  map_add' := by
    intro B D
    funext i j k l
    let e := (chartQuotientEquiv (d:=3) ι i G hG hideal).symm
    let r := sectionRatio G hG ι hideal i
    exact map_add e (evaluate f B.val _ (r j) (r k) (r l))
      (evaluate f D.val _ (r j) (r k) (r l))
  map_smul' := by
    intro t B
    funext i j k l
    let e := (chartQuotientEquiv (d:=3) ι i G hG hideal).symm
    let r := sectionRatio G hG ι hideal i
    have hc : e (AffineSmoothness.coefficientMap f (subschemeChart ι i) t) =
        Ideal.Quotient.mk _ (C t) := by
      apply e.symm.injective
      rw [RingEquiv.symm_apply_apply]
      exact (chartPresentation_C ι i t).symm
    change e (evaluate f (t • B.val) _ (r j) (r k) (r l)) =
      t • e (evaluate f B.val _ (r j) (r k) (r l))
    rw [evaluate_smul, map_mul, hc]
    exact (Algebra.smul_def t (e (evaluate f B.val _ (r j) (r k) (r l)))).symm

theorem testCharts_injective : Function.Injective (testCharts ι G hG hideal) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro T hT
  let A := evaluate f T.val
  have hA : Laws f A := T.property
  apply Subtype.ext
  change A = 0
  apply cover_zero hA (subschemeChart ι) (fun i => isAffineOpen_subschemeChart ι i)
    (ChartComparison.iSup_subschemeChart_eq_top ι)
  intro i
  apply extend_three hA (sectionRatio G hG ι hideal i)
  · intro b c he a
    obtain ⟨p,rfl⟩ := chartPresentation_surjective ι i a
    induction p using MvPolynomial.induction_on with
    | C t =>
      rw [chartPresentation_C]
      exact hA.constant _ t b c
    | add p q hp hq => rw [map_add, hA.add, hp, hq, add_zero]
    | mul_X p j hp =>
      rw [map_mul, hA.leibniz, hp, presentation_X ι G hG hideal, he, mul_zero, mul_zero, add_zero]
  · intro j k l
    apply (chartQuotientEquiv (d:=3) ι i G hG hideal).symm.injective
    rw [map_zero]
    exact congrFun (congrFun (congrFun (congrFun hT i) j) k) l

theorem testCharts_self (B : StructureSheafBiderivation Z) (hB : B.IsRelative f) :
    testCharts ι G hG hideal (sheafSchouten f B B hB hB) =
      chartValues G hG ι hideal B.toStructureSheafBracket +
      chartValues G hG ι hideal B.toStructureSheafBracket := by
  funext i j k l
  let e := (chartQuotientEquiv (d:=3) ι i G hG hideal).symm
  let r := sectionRatio G hG ι hideal i
  let b := B.bracket (subschemeChart ι i)
  let a := b (r j) (b (r k) (r l)) + b (r k) (b (r l) (r j)) + b (r l) (b (r j) (r k))
  exact map_add e a a

/-- Full scheme-theoretic comparison for a fixed smooth cubic.
All evaluations of the structure-sheaf Schouten operation are taken
before passing to its scalar polynomial equations. -/
theorem sheafIdeal_eq (hN : 5 ≤ n+1) (hG0 : G ≠ 0) (hiso : HasIsolatedGradientZero G)
    (B : Points (n+1) → StructureSheafBiderivation Z)
    (hB : ∀ x, (B x).IsRelative f)
    (hA : ∀ x U a b, (B x).bracket U a b =
      (hypersurfaceGlobalBracket ι G (parameter x) hG hideal).bracket U a b) :
    scalarIdeal (fun x => sheafSchouten f (B x) (B x) (hB x) (hB x)) =
      JacobiEquations.universalIdeal G := by
  rw [← scalarIdeal_comp _ _ (testCharts_injective ι G hG hideal)]
  simp_rw [testCharts_self]
  exact geometricIdeal_eq ι G hG hideal hN hG0 hiso
    (fun x => (B x).toStructureSheafBracket) hA

end NcCubic.Paper.JacobiRestriction
