/- A-v66, interpretation of def:pg-relative-pois-stack. Every
isomorphism between two smooth cubic hypersurfaces over a local complex
algebra comes from a projective linear change of coordinates. -/
module
public import NcCubic.PolarMovingLocal
public import NcCubic.PolarMovingApprox
public import NcCubic.PolarAffineExists
public import NcCubic.PolarLinearSolver
public import NcCubic.PolarDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over)
open IsLocalRing (maximalIdeal)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem normalized_linear {n : ℕ} (hN : 5 ≤ n+1) {A : Type}
    [CommRing A] [Algebra ℂ A] [IsLocalRing A] [IsNoetherianRing A]
    (e : A →+* ℂ) (he : Function.Surjective e)
    (F G : Equation (n+1) A) (φ : over F ≅ over G) (H : Equation (n+1) ℂ)
    (hF : H.form = map e F.form) (hG : H.form = map e G.form)
    (hs : change F G H H e hF hG φ = Iso.refl _) : IsLinear φ := by
  have hj := IsLocalRing.ker_eq_maximalIdeal e he
  let T := patches F G H e hF hG hj φ hs
  exact T.of_solution (by omega)
    (solve (by omega) e hj F T.w (fun i => T.b i ^ T.r)
      (T.approximations (by omega) e he hj H hF hG hs))

theorem local_linear {n : ℕ} (hN : 5 ≤ n+1) {A : Type}
    [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (F G : Equation (n+1) A) (φ : over F ≅ over G) : IsLinear φ :=
  local_of_noetherian (of_normalized normalized_linear hN) F G φ

/-- No residue field restriction is imposed on the local base. -/
theorem exists_change {n : ℕ} (hN : 5 ≤ n+1) {A : Type}
    [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (F G : Equation (n+1) A) (φ : over F ≅ over G) :
    ∃ (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form),
      RelativePGL.LinearChange.overIso F G g hg = φ :=
  local_linear hN F G φ

end NcCubic.Paper.Moving
