/- Pull the target ratios back to a principal open in the domain by the
actual scheme map. The map lies over Spec ℂ, which fixes the values of
constants in the two chart algebras. -/
module
public import NcCubic.PaperLinearActionRatios
public import NcCubic.PaperLinearActionDenominator
public import StacksFrontier.AlgebraicGeometry.Blowup.RelativeProj

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Family Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
open CanonicalHypersurface (embedding)
open DegreeOneChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (φ : Aut (over F)) (j : Fin (n+1))
  {d : ℕ} {a : Cone F} (hd : 0 < d) (ha : a ∈ quotientGrading F.coneIdeal d)

abbrev sourceι (hd : 0 < d) (ha : a ∈ quotientGrading F.coneIdeal d) :=
  Proj.awayι (quotientGrading F.coneIdeal) a ha hd

def OnChart (hd : 0 < d) (ha : a ∈ quotientGrading F.coneIdeal d)
    (u : ChartRing j →+* Functions F a) : Prop :=
  Spec.map (CommRingCat.ofHom u) ≫ chartι j =
    sourceι F hd ha ≫ φ.asIso.hom.left ≫ embedding F.form F.homogeneous

theorem onChart_of_le (hle : Proj.basicOpen (quotientGrading F.coneIdeal) a ≤
    φ.asIso.hom.left ⁻¹ᵁ F.standardOpen j) :
    ∃ u : ChartRing j →+* Functions F a, OnChart F φ j hd ha u := by
  let g := sourceι F hd ha ≫ φ.asIso.hom.left ≫ embedding F.form F.homogeneous
  have hr : Set.range g ⊆ Set.range (chartι j) := by
    rintro _ ⟨x,rfl⟩
    have hx : sourceι F hd ha x ∈ Proj.basicOpen (quotientGrading F.coneIdeal) a :=
      (Proj.opensRange_awayι _ _ ha hd).le (Set.mem_range_self _)
    exact (Proj.opensRange_awayι _ _ (X_mem_one ℂ n j) Nat.one_pos).ge (hle hx)
  let l := IsOpenImmersion.lift (chartι j) g hr
  refine ⟨(Spec.preimage l).hom,?_⟩
  change Spec.map (Spec.preimage l) ≫ chartι j = g
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

variable {F φ j hd ha} {u : ChartRing j →+* Functions F a}

theorem OnChart.constant (hu : OnChart F φ j hd ha u) (x : Fin (n+1) → ℂ)
    (h : eval x F.form = 0) (h0 : evaluate F x h a ≠ 0) (c : ℂ) :
    chartEval (quotientGrading F.coneIdeal) (evaluate F x h) h0
      (u (dehom (polyGrading ℂ n) (X_mem_one ℂ n j) (C c))) = c := by
  have hbase : Spec.map (CommRingCat.ofHom u) ≫ chartι j ≫ projToSpecCoeff ℂ n =
      sourceι F hd ha ≫ structureMap F := by
    rw [← Category.assoc,hu,Category.assoc,Category.assoc]
    exact congrArg (sourceι F hd ha ≫ ·) (Over.w φ.asIso.hom)
  rw [chartι,sourceι,structureMap,embedding,projToSpecCoeff,Proj.awayι_toSpecZero_assoc,
    Proj.map_toSpecZero_assoc,Proj.awayι_toSpecZero_assoc] at hbase
  simp only [← Spec.map_comp] at hbase
  have he := congrArg (fun f => f.hom c) (Spec.map_injective hbase)
  let b := DirectSum.decompose (polyGrading ℂ n) (C c) 0
  have hb : (b : Form (n+1) ℂ) = C c := DirectSum.decompose_of_mem_same _
    ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))
  change u (fromZeroRingHom (polyGrading ℂ n) _ b) =
    fromZeroRingHom (quotientGrading F.coneIdeal) _
      ((quotientMk F.coneIdeal).gradedZeroRingHom b) at he
  rw [← hb,dehom_zero,he,chartEval_constant]
  change evaluate F x h (Ideal.Quotient.mk _ (b : Form (n+1) ℂ)) = c
  rw [evaluate_mk,hb,eval_C]

theorem OnChart.point (hu : OnChart F φ j hd ha u) (x : Fin (n+1) → ℂ)
    (hx : x ≠ 0) (h : eval x F.form = 0) (h0 : evaluate F x h a ≠ 0) :
    let w := (chartEval (quotientGrading F.coneIdeal) (evaluate F x h) h0).comp u
    ∃ hz : (fun i => w (ratio j i)) ≠ 0,
      embedding F.form F.homogeneous (φ.asIso.hom.left (LinearAction.point F x hx h)) =
        ambientPoint (fun i => w (ratio j i)) hz := by
  let r := chartEval (quotientGrading F.coneIdeal) (evaluate F x h) h0
  obtain ⟨hz,he⟩ := ambient_of_ratios j (r.comp u) (hu.constant x h h0)
  have hpt : sourceι F hd ha (prime r) = LinearAction.point F x hx h :=
    awayι_chartEval _ _ _ _ _ _
  refine ⟨hz,?_⟩
  rw [← hpt]
  unfold OnChart at hu
  exact (congrArg (fun f => f (prime r)) hu.symm).trans he

end NcCubic.Paper.LinearAction
