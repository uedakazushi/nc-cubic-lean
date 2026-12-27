/- Local homogeneous coordinates for a complex scheme isomorphism
between two smooth cubics. -/
module
public import NcCubic.PaperLinearActionChartsMap

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeIso
open LinearAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Family Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
open CanonicalHypersurface (embedding)
open DegreeOneChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable {n : ℕ} (F : Equation (n+1) ℂ) {G : Equation (n+1) ℂ} (φ : over F ≅ over G) (j : Fin (n+1))
  {d : ℕ} {a : Cone F} (hd : 0 < d) (ha : a ∈ quotientGrading F.coneIdeal d)

def Fraction (hd : 0 < d) (ha : a ∈ quotientGrading F.coneIdeal d)
    (u : ChartRing j →+* Functions F a) : Prop :=
  Spec.map (CommRingCat.ofHom u) ≫ chartι j =
    sourceι F hd ha ≫ φ.hom.left ≫ embedding G.form G.homogeneous

theorem fraction_of_le (hle : Proj.basicOpen (quotientGrading F.coneIdeal) a ≤
    φ.hom.left ⁻¹ᵁ G.standardOpen j) :
    ∃ u : ChartRing j →+* Functions F a, Fraction F φ j hd ha u := by
  let g := sourceι F hd ha ≫ φ.hom.left ≫ embedding G.form G.homogeneous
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

theorem Fraction.constant (hu : Fraction F φ j hd ha u) (x : Fin (n+1) → ℂ)
    (h : eval x F.form = 0) (h0 : evaluate F x h a ≠ 0) (c : ℂ) :
    chartEval (quotientGrading F.coneIdeal) (evaluate F x h) h0
      (u (dehom (polyGrading ℂ n) (X_mem_one ℂ n j) (C c))) = c := by
  have hbase : Spec.map (CommRingCat.ofHom u) ≫ chartι j ≫ projToSpecCoeff ℂ n =
      sourceι F hd ha ≫ structureMap F := by
    rw [← Category.assoc,hu,Category.assoc,Category.assoc]
    exact congrArg (sourceι F hd ha ≫ ·) (Over.w φ.hom)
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

theorem Fraction.point (hu : Fraction F φ j hd ha u) (x : Fin (n+1) → ℂ)
    (hx : x ≠ 0) (h : eval x F.form = 0) (h0 : evaluate F x h a ≠ 0) :
    let w := (chartEval (quotientGrading F.coneIdeal) (evaluate F x h) h0).comp u
    ∃ hz : (fun i => w (ratio j i)) ≠ 0,
      embedding G.form G.homogeneous (φ.hom.left (LinearAction.point F x hx h)) =
        ambientPoint (fun i => w (ratio j i)) hz := by
  let r := chartEval (quotientGrading F.coneIdeal) (evaluate F x h) h0
  obtain ⟨hz,he⟩ := ambient_of_ratios j (r.comp u) (hu.constant x h h0)
  have hpt : sourceι F hd ha (prime r) = LinearAction.point F x hx h :=
    awayι_chartEval _ _ _ _ _ _
  refine ⟨hz,?_⟩
  rw [← hpt]
  unfold Fraction at hu
  exact (congrArg (fun f => f (prime r)) hu.symm).trans he


end

section
variable {n : ℕ} {F : Equation (n+1) ℂ} {G : Equation (n+1) ℂ} {φ : over F ≅ over G} {j : Fin (n+1)}
  {d : ℕ} {a : Cone F} {hd : 0 < d} {ha : a ∈ quotientGrading F.coneIdeal d}
  {u : ChartRing j →+* Functions F a}

theorem Fraction.forms (hu : Fraction F φ j hd ha u) :
    ∃ (k : ℕ) (p : Fin (n+1) → CubicPolynomial (n+1)), 0 < k*d ∧
      (∀ i, (p i).IsHomogeneous (k*d)) ∧
      ∀ (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0),
        ((fun i => eval x (p i)) ≠ 0 ↔ evaluate F x h a ≠ 0) ∧
        ∀ hp : (fun i => eval x (p i)) ≠ 0,
          embedding G.form G.homogeneous (φ.hom.left (LinearAction.point F x hx h)) =
            ambientPoint (fun i => eval x (p i)) hp := by
  obtain ⟨k,p,hk,hp,he⟩ := common_denominator F hd ha (fun i => u (ratio j i))
  refine ⟨k,p,hk,hp,?_⟩
  intro x hx h
  obtain ⟨hz,hval⟩ := he x h
  have hne : (fun i => eval x (p i)) ≠ 0 ↔ evaluate F x h a ≠ 0 := by
    refine ⟨mt hz,fun h0 => ?_⟩
    rw [hval h0]
    obtain ⟨hw,_⟩ := hu.point x hx h h0
    exact smul_ne_zero (pow_ne_zero k h0) hw
  refine ⟨hne,fun hv => ?_⟩
  have h0 := hne.mp hv
  obtain ⟨hw,hw'⟩ := hu.point x hx h h0
  rw [hw']
  exact (ambient_smul _ hw _ (pow_ne_zero k h0) ((hval h0) ▸ hv)).trans
    (by congr 1; exact (hval h0).symm)

variable (F φ)

/-- Homogeneous coordinates on an open neighbourhood of an arbitrary
complex point, expressed entirely in the ambient polynomial ring. -/
theorem local_coordinates (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0) :
    ∃ (d : ℕ) (p : Fin (n+1) → CubicPolynomial (n+1)),
      0 < d ∧ (∀ i, (p i).IsHomogeneous d) ∧ (fun i => eval x (p i)) ≠ 0 ∧
      ∀ (y : Fin (n+1) → ℂ) (hy : y ≠ 0) (hf : eval y F.form = 0)
        (hp : (fun i => eval y (p i)) ≠ 0),
        embedding G.form G.homogeneous (φ.hom.left (point F y hy hf)) =
          ambientPoint (fun i => eval y (p i)) hp := by
  obtain ⟨i,hi⟩ := G.standardOpen_cover (φ.hom.left (point F x hx h))
  have hmem : point F x hx h ∈ φ.hom.left ⁻¹ᵁ G.standardOpen i := hi
  obtain ⟨m,b,hm,hb,hxb,hle⟩ := Stacks.AlgebraicGeometry.ProjShared.exists_basicOpen_homogeneous_le
    (quotientGrading F.coneIdeal) hmem
  obtain ⟨v,hv⟩ := fraction_of_le F φ i hm hb hle
  obtain ⟨k,p,hk,hp,he⟩ := hv.forms
  have h0 : evaluate F x h b ≠ 0 :=
    mt (mem_project (quotientGrading F.coneIdeal) (evaluate F x h) _ hb).mpr hxb
  exact ⟨k*m,p,hk,hp,(he x hx h).1.mpr h0,fun y hy hf => (he y hy hf).2⟩

end
end NcCubic.Paper.RelativeIso
