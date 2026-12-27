/- First integrals as dominant rational maps of schemes. -/
module
public import NcCubic.PaperFibresSchemes
public import Mathlib.AlgebraicGeometry.Birational.Dominant

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Geometry.CanonicalHypersurface JacobianBlocks
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000

theorem rational_maps (n k m : ℕ) (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1)+m)
    (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3) (hne : F ≠ 0)
    (hs : Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)))
    (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
    (f : Potentials (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) :
    let G := polynomialInBasis F b
    ∃ (hG : G.IsHomogeneous 3) (hp : Prime G) (hi : FirstIntegrals n G f hf),
      (total hf hG hp hi).toRationalMap.IsDominant ∧
      (restricted hf hG hp hi).toRationalMap.IsDominant ∧
      topologicalKrullDim (scheme (k+1) m) = ↑(m+k) ∧
      topologicalKrullDim (scheme k m) = ↑(n-2*(k+1)) ∧
      IsClosedImmersion (inclusion k m) ∧
      (∀ z, inclusion k m (closedEquiv k m z).val =
        (closedEquiv (k+1) m (embedBase k m z)).val) ∧
      OnOpen (Dominant.Ambient G f hf) ∧ OnOpen (Dominant.Restricted hsum hf) ∧
      Integrals.Leaves n hsum hf := by
  obtain ⟨_,hl,ha⟩ := fibresDominant n k m hN he F hF hne hs P b f hf hP hsum
  have hG := BlockHessian.homogeneous_in_basis hF b
  have hp := basis_prime (by omega) hF ((smooth_iff_isolated_gradient F hF hne).mp hs) b
  obtain ⟨hd,hU⟩ := ambient_image hf hG hp hl.integrals ha
  obtain ⟨hd',hV⟩ := cubic_image hf hG hp hl.integrals ha
  obtain ⟨da,dc⟩ := dimensions hN he
  exact ⟨hG,hp,hl.integrals,(Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr hd,
    (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr hd',
    da,dc,inclusion_closed _ _,inclusion_realizes,hU,hV,hl⟩

end NcCubic.Paper.Fibres.Weighted
