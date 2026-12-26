/- Actual global vector fields and their decomposable Poisson tensors.
The Schouten identity below works on singular schemes as well. -/
module
public import NcCubic.Geometry.GeometricStatement
public import NcCubic.Geometry.NativeExteriorWedge
public import NcCubic.Geometry.BivectorLinearity
public import NcCubic.Geometry.TangentRelative
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.VectorFields
open AlgebraicGeometry CategoryTheory Geometry

section Ring
variable {A : Type} [CommRing A] (d e : Derivation ℤ A A)

def det (a b : A) := d a * e b - e a * d b

theorem det_jacobi (h : ∀ a b, d a * (d (e b) - e (d b)) -
    (d (e a) - e (d a)) * d b = 0) (a b c : A) :
    det d e a (det d e b c) + det d e b (det d e c a) + det d e c (det d e a b) = 0 := by
  calc
    _ = -(e a * (d b * (d (e c) - e (d c)) - (d (e b) - e (d b)) * d c) +
      e b * (d c * (d (e a) - e (d a)) - (d (e c) - e (d c)) * d a) +
      e c * (d a * (d (e b) - e (d b)) - (d (e a) - e (d a)) * d b)) := by
        simp only [det,map_sub,Derivation.leibniz,smul_eq_mul]
        ring
    _ = 0 := by rw [h,h,h]; simp

end Ring

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
abbrev Fields (f : X ⟶ Spec (CommRingCat.of ℂ)) := Γ(tangentSheaf f,⊤)

def act (D : Fields f) (U : X.Opens) : Derivation ℤ Γ(X,U) Γ(X,U) :=
  tangentSectionDerivation f U ((tangentSheaf f).val.map (homOfLE le_top).op D)

theorem restrict (D : Fields f) {U V : X.Opens} (h : V ≤ U) (a : Γ(X,U)) :
    X.presheaf.map (homOfLE h).op (act D U a) =
      act D V (X.presheaf.map (homOfLE h).op a) := by
  refine (tangentSectionDerivation_natural f h _ a).trans ?_
  have he := (tangentSheaf f).val.map_comp_apply
    (homOfLE (show U ≤ ⊤ from le_top)).op (homOfLE h).op D
  exact congrArg (fun t => tangentSectionDerivation f V t
    (X.presheaf.map (homOfLE h).op a)) he.symm

def wedge (D E : Fields f) : AlgebraicBivector f :=
  exteriorWedgeAlternating (tangentSheaf f) ⊤ ![D,E]

theorem wedge_apply (D E : Fields f) (U : X.Opens) (a b : Γ(X,U)) :
    (algebraicBivectorBracket f (wedge D E)).bracket U a b = det (act D U) (act E U) a b := by
  rw [algebraicBivectorBracket_eq_sectionBracket,wedge]
  have he := exteriorWedgeAlternating_natural (tangentSheaf f)
    (homOfLE (show U ≤ ⊤ from le_top)) ![D,E]
  exact (congrArg (fun t => bivectorSectionBracket f U t a b) he).trans
    (bivectorSectionBracket_native_wedge f U (fun i =>
      (tangentSheaf f).presheaf.map (homOfLE le_top).op (![D,E] i)) a b)

def Independent (D E : Fields f) : Prop :=
  ∃ (U : X.Opens) (a b : Γ(X,U)), det (act D U) (act E U) a b ≠ 0

theorem nonzero {D E : Fields f} (h : Independent D E) : wedge D E ≠ 0 := by
  obtain ⟨U,a,b,h⟩ := h
  intro he
  apply h
  rw [← wedge_apply,he,algebraicBivectorBracket_zero]

theorem poisson (D E : Fields f)
    (h : ∀ (U : X.Opens) (a b : Γ(X,U)), act D U a *
      (act D U (act E U b) - act E U (act D U b)) -
      (act D U (act E U a) - act E U (act D U a)) * act D U b = 0) :
    BivectorSatisfiesJacobi f (wedge D E) := by
  intro U a b c
  simp only [wedge_apply]
  exact det_jacobi _ _ (h U) a b c

end NcCubic.Paper.VectorFields
