/- A-v66, prop:pg-first-integrals, the case without weight-one
coordinates. In this indexing there are k+1 cubic blocks and the
restricted target is ordinary projective space of dimension k−1.
This includes the case of two blocks, with target a single point. -/
module
public import NcCubic.PaperFibresOrdinaryLeaves

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable {k n : ℕ} {F : Poly (k+1) 0} {f : Potentials (k+1) 0}
    (hf : ∀ s, (f s).IsHomogeneous 3)

open Geometry.CanonicalHypersurface JacobianBlocks Integrals

structure OrdinaryProjection (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf) : Prop where
  base : OrdinaryPresentation k
  dimension : topologicalKrullDim (ordinaryScheme k) = ↑(k-1) ∧ k-1 = n-2*(k+1)
  dominant : (ordinaryRestricted hf hF hp hi).toRationalMap.IsDominant
  domain : ∀ {x : Space (k+1) 0} {hx : x ≠ 0} {u : cubic F},
    Join.inclusion (cubicIdeal F) u = sourcePoint x hx →
      (u ∈ (ordinaryRestricted hf hF hp hi).domain ↔ values (truncated f) x ≠ 0)
  realizes : ∀ {x : Space (k+1) 0} {hx : x ≠ 0} {u : cubic F},
    Join.inclusion (cubicIdeal F) u = sourcePoint x hx →
    ∀ z : Projectivization ℂ (Values k 0),
      (projectiveMap (truncated f) (weight_truncated hf) (Projectivization.mk ℂ x hx)).map
        (ordinaryEquiv k) = some z ↔
      ∃ h : u ∈ (ordinaryRestricted hf hF hp hi).domain,
        (ordinaryRestricted hf hF hp hi).hom ⟨u,h⟩ = (ordinaryClosedEquiv k z).val
  general : OrdinaryGeneral hsum hf
  leaf : ∀ (b : Projectivization ℂ (Values k 0)) (p : Integrals.Point (k+1) 0),
    p ∈ ordinaryFibre F f hf b → CubicLeaf hsum (connectedComponentIn (ordinaryFibre F f hf b) p)

theorem ordinary_projection_of_images (he : n+2 = 3*(k+1)) (hsum : F = ∑ s, part f s)
    (hF : F.IsHomogeneous 3) (hp : Prime F) (hl : Leaves n hsum hf)
    (ha : Dominant.Images hsum hf) :
    OrdinaryProjection hsum hf hF hp hl.integrals := by
  obtain ⟨hd,hu⟩ := cubic_image hf hF hp hl.integrals ha
  have hk := (hl.ordinary rfl).1
  refine ⟨ordinary_presentation k,⟨ordinary_dimension hk,by omega⟩,?_,?_,?_,
    ordinary_general hf hu,ordinary_leaf hf hl⟩
  · exact ordinary_restricted_dom hf hF hp hl.integrals
      ((Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr hd)
  · exact fun hu => cubic_domain_iff hf hu
  · exact fun hu => ordinary_cubic_realizes hf hu

theorem ordinary_projection (n k : ℕ) (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1))
    (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3) (hne : F ≠ 0)
    (hs : Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)))
    (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) 0) ℂ (CoordinateSpace (n+2)))
    (f : Potentials (k+1) 0) (hf : ∀ s, (f s).IsHomogeneous 3) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) :
    let G := polynomialInBasis F b
    ∃ (hG : G.IsHomogeneous 3) (hp : Prime G) (hi : FirstIntegrals n G f hf),
      OrdinaryProjection hsum hf hG hp hi := by
  obtain ⟨_,hl,ha⟩ := fibresDominant n k 0 hN he F hF hne hs P b f hf hP hsum
  have hG := BlockHessian.homogeneous_in_basis hF b
  have hp := basis_prime (by omega) hF ((smooth_iff_isolated_gradient F hF hne).mp hs) b
  exact ⟨hG,hp,hl.integrals,ordinary_projection_of_images hf he hsum hG hp hl ha⟩

end NcCubic.Paper.Fibres.Weighted
