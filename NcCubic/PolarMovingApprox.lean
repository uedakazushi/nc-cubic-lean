/- Lift the identity on the special fibre and compare its successive
lifts with the same chart equations over the original base. -/
module
public import NcCubic.PolarMovingSystem
public import NcCubic.PolarAffineReduce
public import NcCubic.PolarAffineInduce

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over)
open IsLocalRing (maximalIdeal)
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
  {F G : Equation (n+1) A} {φ : over F ≅ over G}

theorem Patches.approximations (T : Patches φ) (hN : 4 ≤ n+1)
    (e : A →+* ℂ) (he : Function.Surjective e) (hj : RingHom.ker e = maximalIdeal A)
    (H : Equation (n+1) ℂ) (hF : H.form = map e F.form) (hG : H.form = map e G.form)
    (hs : change F G H H e hF hG φ = Iso.refl _) :
    Approximations F T.w (fun i => T.b i ^ T.r) e hj := by
  intro d hd
  let r := Ideal.Quotient.mk (maximalIdeal A ^ d)
  have hr : maximalIdeal A ^ d ≤ RingHom.ker r := by rw [Ideal.mk_ker]
  obtain ⟨k,hk,hφ⟩ := modulo_pow_identity φ hN e he H hF hG hs (maximalIdeal A) hj d hd
  refine ⟨k.1,?_,?_⟩
  · exact congrArg (fun g : Change (n+1) ℂ => g.1.val) hk
  · intro i j
    dsimp only
    rw [map_pow]
    exact T.reduced_ratio (F.base r) (G.base r) r rfl rfl hr k hφ i j

omit [Algebra ℂ A] in
/-- A solution of the same matrix system over A determines the original
isomorphism on every principal patch. -/
theorem Patches.of_solution (T : Patches φ) (hN : 2 ≤ n+1)
    (h : ∃ M, Equations F T.w (fun i => T.b i ^ T.r) M) : IsLinear φ := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨u,hu⟩ := T.induces M hN hM
  exact ⟨(M,u),hu⟩

end NcCubic.Paper.Moving
