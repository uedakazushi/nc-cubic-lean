/- The rational map on the cubic, with its target in the
standard grading. The affine tuple is evaluated on the original
domain of definition. -/
module
public import NcCubic.PaperFibresOrdinaryMap
public import NcCubic.PaperFibresSchemes
public import Mathlib.AlgebraicGeometry.Birational.Dominant

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable {k n : ℕ} {F : Poly (k+1) 0} {f : Potentials (k+1) 0}
    (hf : ∀ s, (f s).IsHomogeneous 3)

def ordinaryCubicMap (F : Poly (k+1) 0) (hf : ∀ s, (f s).IsHomogeneous 3) :
    (cubicDomain F hf).toScheme ⟶ ordinaryScheme k :=
  cubicMap F hf ≫ (ordinaryIso k).hom

theorem ordinary_cubic_realizes {x : Space (k+1) 0} {hx : x ≠ 0} {u : cubic F}
    (hu : Join.inclusion (cubicIdeal F) u = sourcePoint x hx)
    (z : Projectivization ℂ (Values k 0)) :
    (projectiveMap (truncated f) (weight_truncated hf) (Projectivization.mk ℂ x hx)).map
        (ordinaryEquiv k) = some z ↔
      ∃ h : u ∈ cubicDomain F hf, ordinaryCubicMap F hf ⟨u,h⟩ = (ordinaryClosedEquiv k z).val := by
  obtain ⟨w,rfl⟩ := (ordinaryEquiv k).surjective z
  rw [← Option.map_some,Option.map_inj_right (f := ordinaryEquiv k)
    (fun _ _ e => (ordinaryEquiv k).injective e),cubic_realizes hf hu,ordinaryClosed_commutes]
  refine exists_congr fun h => ?_
  exact (Scheme.homeoOfIso (ordinaryIso k)).injective.eq_iff.symm

theorem ordinary_cubic_value {x : Space (k+1) 0} {hx : x ≠ 0} {u : cubic F}
    (hu : Join.inclusion (cubicIdeal F) u = sourcePoint x hx)
    (hv : values (truncated f) x ≠ 0) :
    ordinaryCubicMap F hf ⟨u,(cubic_domain_iff hf hu).mpr hv⟩ =
      ordinaryTuple k (values (truncated f) x) hv := by
  obtain ⟨_,e⟩ := (ordinary_cubic_realizes hf hu (Projectivization.mk ℂ _ hv)).mp
    (by rw [projectiveMap_mk,partialPoint_of_ne hv]; rfl)
  exact e.trans (ordinaryClosed_mk _ _ _)

variable (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf)

def ordinaryRestricted (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf) :
    (cubic F).PartialMap (ordinaryScheme k) :=
  (restricted hf hF hp hi).compHom (ordinaryIso k).hom

theorem ordinary_restricted_dom
    (hd : (restricted hf hF hp hi).toRationalMap.IsDominant) :
    (ordinaryRestricted hf hF hp hi).toRationalMap.IsDominant := by
  have := (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp hd
  apply (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
  change IsDominant ((restricted hf hF hp hi).hom ≫ (ordinaryIso k).hom)
  infer_instance

theorem ordinary_dimension (hk : 0 < k) :
    topologicalKrullDim (ordinaryScheme k) = ↑(k-1) :=
  (Scheme.homeoOfIso (ordinaryIso k)).isHomeomorph.topologicalKrullDim_eq.symm.trans
    (dimension (by omega))

end NcCubic.Paper.Fibres.Weighted
