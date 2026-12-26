/- The Schouten bracket in bidegree (2,2) as an alternating triderivation
on the structure sheaf. -/
module
public import NcCubic.PaperJacobiPolynomial
public import NcCubic.Geometry.SheafBiderivation

@[expose] public noncomputable section
namespace NcCubic.Paper.Schouten
open AlgebraicGeometry CategoryTheory Geometry
variable {X : Scheme} (B D : StructureSheafBiderivation X)

/-- The multiderivation convention for the bracket of two bivectors. -/
def onOpens (U : X.Opens) (a b c : Γ(X,U)) : Γ(X,U) :=
  eval (B.bracket U) (D.bracket U) a b c

theorem restrict {U V : X.Opens} (h : V ≤ U) (a b c : Γ(X,U)) :
    X.presheaf.map (homOfLE h).op (onOpens B D U a b c) =
      onOpens B D V (X.presheaf.map (homOfLE h).op a)
        (X.presheaf.map (homOfLE h).op b) (X.presheaf.map (homOfLE h).op c) := by
  simp only [onOpens, eval, map_add, B.restrict, D.restrict]

theorem cyclic (U : X.Opens) (a b c : Γ(X,U)) :
    onOpens B D U a b c = onOpens B D U b c a := by
  unfold onOpens eval
  ring

theorem alternating (U : X.Opens) (a b : Γ(X,U)) :
    onOpens B D U a a b = 0 := by
  simp only [onOpens, eval, D.self_eq_zero, B.self_eq_zero, B.zero_right, D.zero_right, add_zero]
  rw [← B.add_right, ← D.add_right, D.skew U b a, B.skew U b a,
    add_neg_cancel, add_neg_cancel, B.zero_right, D.zero_right, add_zero]

theorem add_left (U : X.Opens) (a b c d : Γ(X,U)) :
    onOpens B D U (a+b) c d = onOpens B D U a c d + onOpens B D U b c d := by
  simp only [onOpens, eval, B.add_left, D.add_left, B.add_right, D.add_right]
  ring

theorem leibniz_left (U : X.Opens) (a b c d : Γ(X,U)) :
    onOpens B D U (a*b) c d =
      a * onOpens B D U b c d + b * onOpens B D U a c d := by
  simp only [onOpens, eval, B.leibniz_left, D.leibniz_left, B.leibniz, D.leibniz,
    B.add_right, D.add_right]
  rw [D.skew U b c, D.skew U a c, B.skew U b c, B.skew U a c]
  ring

/-- Relative biderivations give a triderivation relative to the same base. -/
theorem constant_left {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R))
    (hB : B.IsRelative f) (hD : D.IsRelative f)
    (U : X.Opens) (r : R) (a b : Γ(X,U)) :
    onOpens B D U (AffineSmoothness.coefficientMap f U r) a b = 0 := by
  have hL (T : StructureSheafBiderivation X) (h : T.IsRelative f) (x : Γ(X,U)) :
      T.bracket U (AffineSmoothness.coefficientMap f U r) x = 0 := by
    rw [T.skew, h, neg_zero]
  simp only [onOpens, eval, hL B hB, hL D hD, hB U b r, hD U b r,
    B.zero_right, D.zero_right, add_zero]

/-- Vanishing of the diagonal Schouten bracket is equivalent to Jacobi
on a complex scheme, also on opens with zero section ring. -/
theorem self_onOpens_eq_zero_iff (f : X ⟶ Spec (CommRingCat.of ℂ)) :
    onOpens B B = 0 ↔ ∀ (U : X.Opens) (a b c : Γ(X,U)),
      B.bracket U a (B.bracket U b c) + B.bracket U b (B.bracket U c a) +
        B.bracket U c (B.bracket U a b) = 0 := by
  have h₂ (U : X.Opens) : IsUnit (2 : Γ(X,U)) := by
    have h := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℂ) ≠ 0)).map
      (AffineSmoothness.coefficientMap f U)
    simpa only [map_ofNat] using h
  constructor
  · intro h U a b c
    exact (eval_self_zero_iff (h₂ U) (B.bracket U) a b c).mp
      (congrFun (congrFun (congrFun (congrFun h U) a) b) c)
  · intro h
    funext U a b c
    exact (eval_self_zero_iff (h₂ U) (B.bracket U) a b c).mpr (h U a b c)

end NcCubic.Paper.Schouten
