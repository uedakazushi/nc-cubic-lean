/- Recovering the homogeneous representative from a section:
multiply its coefficient in the normalized chart by xₐᵗ. -/
module
public import NcCubic.PaperLogSectionsValue
public import NcCubic.PaperLogSectionsCharts

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank TrivSqZeroExt LowTwist
open LowTwist.Variety (Jet pair coeff)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k m p : ℕ}

namespace Model
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Y : Model k m 𝒜) (a : BlockIndex k m)
    (x : Space k m) (v : Fin p → Space k m)

variable (t : ℕ) (ha : x a ≠ 0)
    (h : Y.Test a (normalize a x) (fun j => changeTangent a x (v j)))

def homogeneousValue (s : Γ(Atlas.bundle Y.proj p t,⊤)) : ℂ :=
  x a ^ t * Y.value a (normalize a x) (fun j => changeTangent a x (v j)) t h s

variable {d : Unit ⊕ Fin p → ℕ} {g : Unit ⊕ Fin p → Poly k m}
    (hg : ∀ i, (g i).IsHomogeneous (d i))

include ha in
theorem homogeneousValue_eq (ht : ∑ i, d i = t) {s : Γ(Atlas.bundle Y.proj p t,⊤)}
    (hs : Y.Represents hg t s) :
    Y.homogeneousValue a x v t h s = quotientForm g x (fun i => (ℂ ∙ x).mkQ (v i)) := by
  have hw : Twisted t (quotientForm g) := ht ▸ twisted_of_homogeneous hg
  rw [homogeneousValue,Y.evaluates _ _ _ hg _ h hs,
    ← quotientForm_apply g (normalize a x) (fun j => changeTangent a x (v j)),
    hw.transition a x ha v,← mul_assoc,← mul_pow,mul_inv_cancel₀ ha,one_pow,one_mul]

end Model

end NcCubic.Paper.Log.Sections
