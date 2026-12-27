/- Scalar change multiplies degree n elements by the nth power
of the scalar. The Jacobi matrix entries have degree zero. -/
module
public import NcCubic.PaperRelativePGLCoordinates
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open MvPolynomial JacobiEquations Family Family.Incidence
open Stacks.HomogeneousIdeal (mem_quotientGrading_iff)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {A B ι : Type} [CommRing A] [CommRing B] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem scaling (f g : MvPolynomial ι B →+* A) (u : A)
    (hc : ∀ a, g (C a) = f (C a)) (hx : ∀ i, g (X i) = u * f (X i))
    {n : ℕ} {p : MvPolynomial ι B} (hp : p.IsHomogeneous n) :
    g p = u^n * f p := by
  have ef : eval₂Hom (f.comp C) (fun i => f (X i)) = f := by ext <;> simp
  have eg : eval₂Hom (f.comp C) (fun i => u * f (X i)) = g := by ext <;> simp [hc,hx]
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq => rw [map_add,ip,iq,map_add,mul_add]
  | monomial s a ha =>
    have hd : s.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact ha
    rw [← eg,← ef]
    simp only [eval₂Hom_monomial,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,Finsupp.prod,
      mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,hd]
    ring

theorem baseForm_scale (F : Equation N A) (u : Aˣ) (n : ℕ) (p : CoefficientRing N)
    (hp : p ∈ coeffGrading N n) :
    baseForm (F.scale u) p = (u : A)^n * baseForm F p :=
  scaling _ _ _ (fun a => (baseForm_C _ _).trans (baseForm_C _ _).symm)
    (fun j => by rw [baseForm_X,baseForm_X,scale_coeff])
    ((mem_homogeneousSubmodule n _).mp hp)

theorem pairForm_scale (x y : Framed N A) (u : Aˣ) (he : y.val = x.val.scale u)
    (n : ℕ) (p : JacobiRing N) (hp : p ∈ JacobiGrading N n) :
    pairForm y p = (u : A)^n * pairForm x p := by
  obtain ⟨q,hq,rfl⟩ := (mem_quotientGrading_iff _ _).mp hp
  rw [pairForm_mk,pairForm_mk]
  apply scaling _ _ _ _ _ ((mem_homogeneousSubmodule n _).mp hq)
  · intro a
    rw [cone_C,cone_C,he,entry_scale]
  · intro i
    rw [cone_X,cone_X,he]
    exact scale_coeff i _ _

end NcCubic.Paper.RelativePGL
