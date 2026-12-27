/- Finite matrix conditions for an isomorphism of cubics. They use
simultaneously all coordinate ratios on the chosen standard charts. -/
module
public import NcCubic.PolarMovingPow

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family MvPolynomial
open SchemeAut (transformed)
open IsLocalRing (maximalIdeal)
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A : Type} [CommRing A] (F : Equation (n+1) A)
    (w : ∀ i, Fin (n+1) → F.Chart i) (b : ∀ i, F.Chart i)

def Equations (M : GLN (n+1) A) : Prop :=
  ∀ i j, w i j * transformed F M i i = b i * transformed F M i j

variable [IsLocalRing A] (e : A →+* ℂ) (hj : RingHom.ker e = maximalIdeal A)

def Approximations : Prop :=
  ∀ d (hd : 1 ≤ d),
    let r := Ideal.Quotient.mk (maximalIdeal A ^ d)
    ∃ M : GLN (n+1) (A ⧸ maximalIdeal A ^ d),
      M.val.map (residueMap (maximalIdeal A) e hj d hd) = 1 ∧
      Equations (F.base r) (fun i j => F.baseChart r i (w i j)) (fun i => F.baseChart r i (b i)) M

end NcCubic.Paper.Moving
