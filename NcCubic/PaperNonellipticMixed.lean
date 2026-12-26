/- Polarization of the geometric comparison, to identify the tangent
equations with the actual mixed Schouten operation. -/
module

public import NcCubic.PaperNonellipticJacobiSheaf
public import NcCubic.Geometry.StandardRepresentativeLinearity

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Stacks.ProjectiveChart Geometry AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

theorem contraction_add {N : ℕ} (G : CubicPolynomial N) (P Q : Trivector N) :
    contractionCoefficients G (P+Q) = contractionCoefficients G P + contractionCoefficients G Q := by
  funext i j
  simp only [contractionCoefficients, trivectorCoefficient, add_apply, map_add, add_mul,
    Finset.sum_add_distrib, Pi.add_apply]

def mixed {N : ℕ} (G : CubicPolynomial N) (hG : G.IsHomogeneous 3)
    (P Q : Trivector N) : space G := jq G hG (P+Q) - jq G hG P - jq G hG Q

theorem mixed_val {N : ℕ} (G : CubicPolynomial N) (hG : G.IsHomogeneous 3)
    (P Q : Trivector N) : (mixed G hG P Q).val =
    Schouten.coefficients (contractionCoefficients G P) (contractionCoefficients G Q) := by
  funext i j k
  rw [Schouten.coefficients_eq_polarization, ← contraction_add]
  rfl

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})
local notation "f" => ι ≫ projToSpecCoeff ℂ n

theorem testCharts_mixed (B D : StructureSheafBiderivation Z)
    (hB : B.IsRelative f) (hD : D.IsRelative f) (E : StructureSheafBracket Z)
    (hE : ∀ U a b, E.bracket U a b = B.bracket U a b + D.bracket U a b) :
    testCharts ι G hG hideal (sheafSchouten f B D hB hD) =
      chartValues G hG ι hideal E - chartValues G hG ι hideal B.toStructureSheafBracket -
      chartValues G hG ι hideal D.toStructureSheafBracket := by
  funext i j k l
  let e := (chartQuotientEquiv (d:=3) ι i G hG hideal).symm
  let r := sectionRatio G hG ι hideal i
  let U := subschemeChart ι i
  let a := r j
  let b := r k
  let c := r l
  let J (T : StructureSheafBracket Z) :=
    T.bracket U a (T.bracket U b c) + T.bracket U b (T.bracket U c a) +
      T.bracket U c (T.bracket U a b)
  change e (Schouten.onOpens B D U a b c) =
    e (J E) - e (J B.toStructureSheafBracket) - e (J D.toStructureSheafBracket)
  rw [← map_sub, ← map_sub]
  apply congrArg e
  simp only [J, hE, B.add_right, D.add_right, Schouten.onOpens, Schouten.eval]
  ring

theorem mixed_iff (hN : 5 ≤ n+1) (hG0 : G ≠ 0) (hiso : HasIsolatedGradientZero G)
    (P Q : Trivector (n+1)) (B D : StructureSheafBiderivation Z)
    (hB : B.IsRelative f) (hD : D.IsRelative f)
    (hP : ∀ U a b, B.bracket U a b =
      (hypersurfaceGlobalBracket ι G P hG hideal).bracket U a b)
    (hQ : ∀ U a b, D.bracket U a b =
      (hypersurfaceGlobalBracket ι G Q hG hideal).bracket U a b) :
    Schouten.onOpens B D = 0 ↔
      Schouten.coefficients (contractionCoefficients G P) (contractionCoefficients G Q) = 0 := by
  let E := hypersurfaceGlobalBracket ι G (P+Q) hG hideal
  have hE : ∀ U a b, E.bracket U a b = B.bracket U a b + D.bracket U a b := by
    intro U a b
    rw [hP,hQ]
    exact hypersurfaceGlobalBracket_add_trivector ι G P Q hG hideal U a b
  have ht : testCharts ι G hG hideal (sheafSchouten f B D hB hD) =
      toCharts G (mixed G hG P Q) := by
    rw [testCharts_mixed ι G hG hideal B D hB hD E hE,
      chart_values_standard G hG ι hideal (P+Q) E (fun _ _ _ => rfl),
      chart_values_standard G hG ι hideal P _ hP,
      chart_values_standard G hG ι hideal Q _ hQ, mixed, map_sub, map_sub]
  rw [← mixed_val G hG]
  change (sheafSchouten f B D hB hD).val = (0 : triderivations f).val ↔
    (mixed G hG P Q).val = (0 : space G).val
  rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← (testCharts_injective ι G hG hideal).eq_iff,
    ← (toCharts_injective G hN hG0 hG hiso).eq_iff, map_zero, map_zero, ht]

end NcCubic.Paper.JacobiRestriction
