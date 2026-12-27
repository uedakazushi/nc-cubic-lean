/- Reading a global section in the degree-one Serre frame. The
coefficient comes from the actual tensor-section isomorphism. -/
module
public import NcCubic.PaperLogSectionsGlue

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory LowTwist
open LowTwist.Variety (res)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Atlas
variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a b : ι)
variable (f : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of ℂ))
    {p : ℕ} (t : ℕ) (d : Fin (p+1) → ℕ) (q : ∀ i, 𝒜 (d i))

def inFrame (p : ℕ) (s : Γ(bundle f p t,⊤)) : Γ(differentialForms f p,Z.U a) :=
  (Equiv.ofBijective _ (Z.generator_bijection a t
    (show (t : ℤ) * ((1 : ℕ) : ℤ) = ↑t by simp) le_rfl (differentialForms f p))).symm
    (restrict (bundle f p t) le_top s)

theorem tensor_inFrame (s : Γ(bundle f p t,⊤)) :
    restrict (bundle f p t) (show Z.U a ≤ ⊤ from le_top) s =
      tmul _ _ (Z.inFrame a f t p s) (Z.frame a t le_rfl) := by
  exact ((Equiv.ofBijective _ (Z.generator_bijection a t
    (show (t : ℤ) * ((1 : ℕ) : ℤ) = ↑t by simp) le_rfl (differentialForms f p))).apply_symm_apply
    (restrict (bundle f p t) le_top s)).symm

theorem inFrame_eq {s : Γ(bundle f p t,⊤)} (hs : Z.Represents f t d q s) :
    Z.inFrame a f t p s = Z.coefficient a f d q :=
  (Z.coefficient_unique a f t d q hs _).mp (Z.tensor_inFrame a f t s)

end Atlas

end NcCubic.Paper.Log.Sections
