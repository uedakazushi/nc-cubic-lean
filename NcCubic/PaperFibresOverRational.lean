/- The rational first-integral maps are maps over the complex numbers. -/
module
public import NcCubic.PaperFibresOver
public import NcCubic.PaperFibresRational

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {k m n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hi : FirstIntegrals n F f hf)

theorem rational_over :
    let S := Spec (CommRingCat.of ℂ)
    let _ : (ambient (k+1) m).Over S := ⟨ambientToCoeff (k+1) m⟩
    let _ : (cubic F).Over S := ⟨cubicToCoeff F⟩
    let _ : (scheme (k+1) m).Over S := ⟨toCoeff (k+1) m⟩
    let _ : (scheme k m).Over S := ⟨toCoeff k m⟩
    (total hf hF hp hi).toRationalMap.IsOver S ∧
    (restricted hf hF hp hi).toRationalMap.IsOver S ∧
    (inclusion k m).IsOver S ∧ (Join.inclusion (cubicIdeal F)).IsOver S := by
  intro S _ _ _ _
  refine ⟨⟨total hf hF hp hi,Scheme.PartialMap.isOver_iff.mpr ?_,rfl⟩,
    ⟨restricted hf hF hp hi,Scheme.PartialMap.isOver_iff.mpr ?_,rfl⟩,⟨inclusion_over k m⟩,⟨rfl⟩⟩
  · exact integralMap_over (system f) (weight_system hf)
  · exact cubicMap_over F hf

end NcCubic.Paper.Fibres.Weighted
