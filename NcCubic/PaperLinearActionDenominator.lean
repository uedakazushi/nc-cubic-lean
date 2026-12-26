/- Simultaneous lifting from a degree-zero chart of the hypersurface
to forms of one positive degree in the ambient polynomial ring. One
extra factor of the chart equation cuts out the complement. -/
module
public import NcCubic.PaperLinearActionChart

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Family Filter
open Stacks.HomogeneousIdeal (quotientGrading)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (F : Equation N ℂ)

abbrev Cone := Form N ℂ ⧸ F.coneIdeal.toIdeal
abbrev Functions (a : Cone F) := Away (quotientGrading F.coneIdeal) a

theorem common_denominator {d : ℕ} (hd : 0 < d) {a : Cone F}
    (ha : a ∈ quotientGrading F.coneIdeal d) (z : Fin N → Functions F a) :
    ∃ (k : ℕ) (p : Fin N → Form N ℂ), 0 < k*d ∧
      (∀ i, (p i).IsHomogeneous (k*d)) ∧
      ∀ (x : Fin N → ℂ) (h : eval x F.form = 0),
        (evaluate F x h a = 0 → (fun i => eval x (p i)) = 0) ∧
        ∀ h0 : evaluate F x h a ≠ 0, (fun i => eval x (p i)) =
          evaluate F x h a ^ k • (fun i => chartEval (quotientGrading F.coneIdeal)
            (evaluate F x h) h0 (z i)) := by
  have hfull : ∀ᶠ k : ℕ in atTop, ∀ i, a ^ k • (z i).val ∈
      algebraMap _ (Localization.Away a) '' (quotientGrading F.coneIdeal (k • d) : Set (Cone F)) :=
    eventually_all.mpr (fun i => Away.eventually_smul_mem ha (z i))
  obtain ⟨k,hk⟩ := hfull.exists
  obtain ⟨A,hA,eA⟩ := ha
  have hlift (i : Fin N) : ∃ b : Form N ℂ, b.IsHomogeneous (k*d) ∧
      algebraMap _ (Localization.Away a) (Ideal.Quotient.mk F.coneIdeal.toIdeal b) =
        a ^ k • (z i).val := by
    obtain ⟨p,⟨b,hb,rfl⟩,he⟩ := hk i
    exact ⟨b,(mem_homogeneousSubmodule _ _).mp hb,he⟩
  choose b hb he using hlift
  refine ⟨k+1,fun i => b i * A,Nat.mul_pos (Nat.succ_pos _) hd,?_,?_⟩
  · intro i
    rw [Nat.add_mul,one_mul]
    exact (hb i).mul ((mem_homogeneousSubmodule _ _).mp hA)
  · intro x h
    have hv : eval x A = evaluate F x h a :=
      congrArg (evaluate F x h) eA
    constructor
    · intro hz
      funext i
      rw [map_mul,hv,hz,mul_zero]
      rfl
    · intro h0
      funext i
      have hc := chartEval_mul _ _ h0 (z i) _ _ (he i)
      rw [evaluate_mk,map_pow] at hc
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,hv,hc,pow_succ]
      ring

end NcCubic.Paper.LinearAction
