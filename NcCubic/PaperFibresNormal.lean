/- From an arbitrary nonzero Poisson bivector to a single block
presentation, its two dominant rational maps, and the analytic leaves. -/
module
public import NcCubic.PaperFibresOriginal
public import NcCubic.PaperNormal

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry MvPolynomial BlockRank CategoryTheory Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem normal_integrals {n : ℕ} (hN : 5 ≤ n+2)
    {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient (n+1)) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (F : CubicPolynomial (n+2)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))) (hπ : π ≠ 0)
    (hj : BivectorSatisfiesJacobi _ π) :
    ∃ (k m : ℕ) (he : n+2 = 3*(k+1)+m)
      (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3)
      (hsum : polynomialInBasis F b = ∑ s, part f s),
      NormalDisplay ι F hF hideal π ⟨k+1,m,Nat.succ_pos _,he,b,f,hf,hsum⟩ ∧
      ∃ a q, Fibres.Weighted.Coordinates.Diagram ι b hf hsum a q := by
  obtain ⟨D,hD⟩ := (normal (n+1) hN Z ι F hne hF hideal).1 π hπ hj
  obtain ⟨k,m,hk,he,b,f,hf,hsum⟩ := D
  cases k with
  | zero => omega
  | succ k =>
    let D : BlockData F := ⟨k+1,m,hk,he,b,f,hf,hsum⟩
    exact ⟨k,m,he,b,f,hf,hsum,hD,Fibres.Weighted.Coordinates.diagram
      ι hF b hf hsum hideal hN he hne D.tensor D.block⟩

end NcCubic.Paper
