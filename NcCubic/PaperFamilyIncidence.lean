/- The total space of the twisted exterior cube, globally. Projective
coordinates record the cubic line, while the affine coordinates record
the image of the tensor in exterior cube times the vector space of
cubics. The incidence equations require each row to lie on the line. -/
module
public import NcCubic.PaperFamilySmoothProjective
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev MatrixRing (N : ℕ) := MvPolynomial (Coeff N × Variables N) ℂ
abbrev Ambient (N : ℕ) := MvPolynomial (Coeff N) (MatrixRing N)
abbrev grading (N : ℕ) := homogeneousSubmodule (Coeff N) (MatrixRing N)

variable {N : ℕ}

def equation (a b : Coeff N) (s : Variables N) : Ambient N :=
  C (X (a,s)) * X b - C (X (b,s)) * X a

def rankIdeal (N : ℕ) : HomogeneousIdeal (grading N) where
  toSubmodule := Ideal.span (Set.range fun t : Coeff N × Coeff N × Variables N =>
    equation t.1 t.2.1 t.2.2)
  is_homogeneous' := Ideal.homogeneous_span _ _ (by
    rintro _ ⟨⟨a,b,s⟩,rfl⟩
    exact ⟨1,(mem_homogeneousSubmodule 1 _).mpr
      ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))⟩)

def constantIdeal (J : Ideal (MatrixRing N)) : HomogeneousIdeal (grading N) where
  toSubmodule := Ideal.map C J
  is_homogeneous' := by
    rw [← Ideal.span_eq J,Ideal.map_span]
    apply Ideal.homogeneous_span
    rintro _ ⟨p,_,rfl⟩
    exact ⟨0,(mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _)⟩

def ideal (J : Ideal (MatrixRing N)) : HomogeneousIdeal (grading N) := rankIdeal N ⊔ constantIdeal J

theorem ideal_eq (J : Ideal (MatrixRing N)) :
    (ideal J).toIdeal = (rankIdeal N).toIdeal ⊔ J.map C := rfl

theorem equation_mem (a b : Coeff N) (s : Variables N) :
    equation a b s ∈ (rankIdeal N).toIdeal := Ideal.subset_span ⟨(a,b,s),rfl⟩

variable (d : Coeff N)
abbrev LocalRing := Parameters N (BaseRing d)

def matrixEval : MatrixRing N →+* LocalRing d :=
  eval₂Hom (C.comp C) (fun t => C (chartCoordinates d t.1) * X t.2)

def restrict : Ambient N →+* LocalRing d :=
  eval₂Hom (matrixEval d) (fun e => C (chartCoordinates d e))

def putCoeffs : BaseRing d →+* Ambient N :=
  eval₂Hom (C.comp C) (fun e => X e.val)

def insert : LocalRing d →+* Ambient N :=
  eval₂Hom (putCoeffs d) (fun s => C (X (d,s)))

theorem restrict_X (e : Coeff N) :
    restrict d (X e) = C (chartCoordinates d e) := eval₂Hom_X' _ _ _
theorem restrict_C (p : MatrixRing N) :
    restrict d (C p) = matrixEval d p := eval₂Hom_C _ _ _
theorem matrixEval_X (e : Coeff N) (s : Variables N) :
    matrixEval d (X (e,s)) = C (chartCoordinates d e) * X s := eval₂Hom_X' _ _ _

theorem restrict_insert : (restrict d).comp (insert d) = RingHom.id _ := by
  ext e
  · simp [restrict,insert,matrixEval,putCoeffs]
  · simp [restrict,insert,matrixEval,putCoeffs,chartCoordinates,e.property]
  · simp [restrict,insert,matrixEval,chartCoordinates]

theorem restrict_rank : (rankIdeal N).toIdeal ≤ RingHom.ker (restrict d) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨a,b,s⟩,rfl⟩
  change restrict d (equation a b s) = 0
  simp only [equation,map_sub,map_mul,restrict_C,restrict_X,matrixEval_X]
  ring

end NcCubic.Paper.Family.Incidence
