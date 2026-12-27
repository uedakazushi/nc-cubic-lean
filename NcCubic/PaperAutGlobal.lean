/- Compatibility of the group scheme action on arbitrary test schemes.
The condition on the pushforward of the represented structure is local
on the test scheme and is tested after every affine pullback. -/
module
public import NcCubic.PaperAutArbitrary
public import NcCubic.PaperAutGeometric

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme
open SchemeOrbit (Base)
open ProjectiveAut (Poisson)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1) {T : Over Base}

abbrev baseProduct (T : Over Base) := Model.canonical (over F) T

theorem allAutomorphisms_affine {A : Type} [CommRing A] [Algebra ℂ A]
    (u : affine A ⟶ T) (p : Sections F T) :
    (baseProduct F T).restrict (scalarModel F A) u (allAutomorphisms F hN T p) =
      automorphisms F hN A (u ≫ p) := restrict_bySection F hN (baseProduct F T) A u p

def PushesOver (φ : (baseProduct F T).group) (x y : T ⟶ Poisson F) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : affine A ⟶ T),
    Pushes (Constant.source F A) ((baseProduct F T).restrict (scalarModel F A) u φ)
      (poissonPoints F hN A (u ≫ x)).val (poissonPoints F hN A (u ≫ y)).val

theorem allAutomorphisms_push_iff (p : Sections F T) (x y : T ⟶ Poisson F) :
    pushed F p x = y ↔ PushesOver F hN (allAutomorphisms F hN T p) x y := by
  constructor
  · rintro rfl A _ _ u
    rw [allAutomorphisms_affine,pushed_comp]
    exact automorphisms_push F hN A _ _
  · intro h
    apply affine_ext
    intro A _ _ u
    have hu := h A u
    rw [allAutomorphisms_affine] at hu
    rw [pushed_comp]
    exact (automorphisms_push_iff F hN A _ _ _).mpr hu

theorem allAutomorphisms_stabilizer (p : Sections F T) (x : T ⟶ Poisson F) :
    pushed F p x = x ↔ PushesOver F hN (allAutomorphisms F hN T p) x x :=
  allAutomorphisms_push_iff F hN p x x

end NcCubic.Paper.SchemeAut
