/- All normalized chart evaluations of a zero section are zero. -/
module
public import NcCubic.PaperLogSectionsNormalized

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
    (p t : ℕ)

theorem inFrame_zero : Z.inFrame a f t p 0 = 0 := by
  apply (Z.generator_bijection a t (show (t : ℤ) * ((1 : ℕ) : ℤ) = ↑t by simp)
    le_rfl (differentialForms f p)).injective
  change tmul _ _ (Z.inFrame a f t p 0) (Z.frame a t le_rfl) = tmul _ _ 0 (Z.frame a t le_rfl)
  rw [← Z.tensor_inFrame,tmul_zero]
  exact map_zero _

end Atlas

open BlockRank
variable {k m p : ℕ}
namespace Model
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Y : Model k m 𝒜) (a : BlockIndex k m)
    (x : Space k m) (v : Fin p → Space k m)

theorem value_zero (t : ℕ) (h : Y.Test a x v) : Y.value a x v t h 0 = 0 := by
  let := h.probe.ev.toAlgebra
  rw [value,Atlas.inFrame_zero,Comparison.atProbe,map_zero,map_zero]

theorem homogeneousValue_zero (t : ℕ)
    (h : Y.Test a (normalize a x) (fun j => changeTangent a x (v j))) :
    Y.homogeneousValue a x v t h 0 = 0 := by
  rw [homogeneousValue,value_zero,mul_zero]

end Model

end NcCubic.Paper.Log.Sections
