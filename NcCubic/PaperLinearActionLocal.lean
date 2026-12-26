/- A projective hypersurface automorphism admits homogeneous coordinates
of one degree near each complex point. The formulas represent the
automorphism wherever they do not all vanish. -/
module
public import NcCubic.PaperLinearActionChartsMap

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Family Geometry
open Stacks.HomogeneousIdeal (quotientGrading)
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {F : Equation (n+1) ℂ} {φ : Aut (over F)} {j : Fin (n+1)}
  {d : ℕ} {a : Cone F} {hd : 0 < d} {ha : a ∈ quotientGrading F.coneIdeal d}
  {u : ChartRing j →+* Functions F a}

theorem OnChart.forms (hu : OnChart F φ j hd ha u) :
    ∃ (k : ℕ) (p : Fin (n+1) → CubicPolynomial (n+1)), 0 < k*d ∧
      (∀ i, (p i).IsHomogeneous (k*d)) ∧
      ∀ (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0),
        ((fun i => eval x (p i)) ≠ 0 ↔ evaluate F x h a ≠ 0) ∧
        ∀ hp : (fun i => eval x (p i)) ≠ 0,
          embedding F.form F.homogeneous (φ.asIso.hom.left (LinearAction.point F x hx h)) =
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
theorem local_forms_pos (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0) :
    ∃ (d : ℕ) (p : Fin (n+1) → CubicPolynomial (n+1)),
      0 < d ∧ (∀ i, (p i).IsHomogeneous d) ∧ (fun i => eval x (p i)) ≠ 0 ∧
      ∀ (y : Fin (n+1) → ℂ) (hy : y ≠ 0) (hf : eval y F.form = 0)
        (hp : (fun i => eval y (p i)) ≠ 0),
        embedding F.form F.homogeneous (φ.asIso.hom.left (point F y hy hf)) =
          ambientPoint (fun i => eval y (p i)) hp := by
  obtain ⟨i,hi⟩ := F.standardOpen_cover (φ.asIso.hom.left (point F x hx h))
  have hmem : point F x hx h ∈ φ.asIso.hom.left ⁻¹ᵁ F.standardOpen i := hi
  obtain ⟨m,b,hm,hb,hxb,hle⟩ := Stacks.AlgebraicGeometry.ProjShared.exists_basicOpen_homogeneous_le
    (quotientGrading F.coneIdeal) hmem
  obtain ⟨v,hv⟩ := onChart_of_le F φ i hm hb hle
  obtain ⟨k,p,hk,hp,he⟩ := hv.forms
  have h0 : evaluate F x h b ≠ 0 :=
    mt (mem_project (quotientGrading F.coneIdeal) (evaluate F x h) _ hb).mpr hxb
  exact ⟨k*m,p,hk,hp,(he x hx h).1.mpr h0,fun y hy hf => (he y hy hf).2⟩

theorem local_forms (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0) :
    ∃ (d : ℕ) (p : Fin (n+1) → CubicPolynomial (n+1)),
      (∀ i, (p i).IsHomogeneous d) ∧ (fun i => eval x (p i)) ≠ 0 ∧
      ∀ (y : Fin (n+1) → ℂ) (hy : y ≠ 0) (hf : eval y F.form = 0)
        (hp : (fun i => eval y (p i)) ≠ 0),
        embedding F.form F.homogeneous (φ.asIso.hom.left (point F y hy hf)) =
          ambientPoint (fun i => eval y (p i)) hp := by
  obtain ⟨d,p,_,hp,h0,he⟩ := local_forms_pos F φ x hx h
  exact ⟨d,p,hp,h0,he⟩

end NcCubic.Paper.LinearAction
