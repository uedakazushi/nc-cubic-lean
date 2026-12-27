/- A local generator of the cubic and the weighted tensor yield
a point of the homogeneous incidence cone. -/
module
public import NcCubic.PaperRelativePGLEntry
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open MvPolynomial JacobiEquations Family Family.Incidence
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def baseForm (F : Equation N A) : CoefficientRing N →+* A :=
  (aeval (coefficients F.form)).toRingHom

theorem baseForm_X (F : Equation N A) (e : Coeff N) :
    baseForm F (X e) = coefficients F.form e := aeval_X _ _

theorem baseForm_C (F : Equation N A) (a : ℂ) :
    baseForm F (C a) = algebraMap ℂ A a := aeval_C _ _

theorem baseForm_base (F : Equation N A) (f : A →ₐ[ℂ] B) :
    f.toRingHom.comp (baseForm F) = baseForm (F.base f.toRingHom) := by
  ext e
  · simp only [RingHom.comp_apply,baseForm_C]
    exact f.commutes _
  · rw [RingHom.comp_apply,baseForm_X,baseForm_X]
    exact (coeff_map _ _ _).symm

abbrev JacobiGrading (N : ℕ) := quotientGrading (ideal (jacobiIdeal N))
abbrev JacobiRing (N : ℕ) := Ambient N ⧸ (ideal (jacobiIdeal N)).toIdeal
abbrev JacobiCoord (d : Coeff N) := coord (jacobiIdeal N) d
abbrev JacobiCoeff (N : ℕ) := parameters (jacobiIdeal N)

variable (x : Framed N A)

def cone : Ambient N →+* A :=
  eval₂Hom (entry x.val) (coefficients x.val.equation.form)

theorem cone_X (e : Coeff N) : cone x (X e) = coefficients x.val.equation.form e :=
  eval₂Hom_X' _ _ _

theorem cone_C (p : MatrixRing N) : cone x (C p) = entry x.val p :=
  eval₂Hom_C _ _ _

theorem cone_ideal : (ideal (jacobiIdeal N)).toIdeal ≤ RingHom.ker (cone x) := by
  rw [ideal_eq,sup_le_iff,Ideal.map_le_iff_le_comap]
  constructor
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨a,b,s⟩,rfl⟩
    change cone x (Incidence.equation a b s) = 0
    rw [Incidence.equation,map_sub,map_mul,map_mul,cone_X,cone_X,cone_C,cone_C,
      entry_X,entry_X]
    ring
  · apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change cone x (C (matrixEquation t)) = 0
    rw [cone_C,entry_equation,JacobiEquations.equation,
      x.property]
    rfl

def pairForm : JacobiRing N →+* A :=
  Ideal.Quotient.lift _ (cone x) (fun _ hp => cone_ideal x hp)

theorem pairForm_mk (p : Ambient N) :
    pairForm x (Ideal.Quotient.mk (ideal (jacobiIdeal N)).toIdeal p) = cone x p := rfl

theorem pairForm_coord (e : Coeff N) :
    pairForm x (JacobiCoord e) = coefficients x.val.equation.form e := by
  change cone x (MvPolynomial.map C (X e)) = _
  rw [map_X,cone_X]

theorem pairForm_baseForm :
    (pairForm x).comp (JacobiCoeff N).toRingHom = baseForm x.val.equation := by
  ext e
  · change cone x (MvPolynomial.map C (C e)) = baseForm _ (C e)
    rw [map_C,cone_C,entry_C,baseForm_C]
  · exact (pairForm_coord x e).trans (baseForm_X _ _).symm

theorem pairForm_base (f : A →ₐ[ℂ] B) (y : Framed N B)
    (h : y.val = x.val.base f.toRingHom) :
    f.toRingHom.comp (pairForm x) = pairForm y := by
  apply Ideal.Quotient.ringHom_ext
  have he : f.toRingHom.comp (cone x) = cone y := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply,cone_C,cone_C,h]
      exact DFunLike.congr_fun (entry_base x.val f) p
    · intro e
      rw [RingHom.comp_apply,cone_X,cone_X,h]
      exact (coeff_map _ _ _).symm
  exact he

end NcCubic.Paper.RelativePGL
