/- For weight-three coordinates the rational map on its open
of definition takes values in ordinary projective space, with the
same nonvanishing condition and the original homogeneous tuple. -/
module
public import NcCubic.PaperFibresOrdinary
public import NcCubic.PaperFibresProjMap

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k K M : ℕ} (p : Base k 0 → Poly K M) (hp : Graded p)

def ordinaryIntegralMap : (domain p hp).toScheme ⟶ ordinaryScheme k :=
  integralMap p hp ≫ (ordinaryIso k).hom

theorem ordinaryIntegralMap_ideal (x : Space K M) (hx : x ≠ 0) (hv : values p x ≠ 0) :
    (ordinaryIntegralMap p hp ⟨sourcePoint x hx,(domain_iff p hp x hx).mpr hv⟩).asHomogeneousIdeal =
      (RingHom.ker (eval (values p x))).homogeneousCore (ordinaryGrading k) := by
  rw [ordinaryIntegralMap,Scheme.Hom.comp_apply,on_sourcePoint p hp x hx hv]
  exact ordinaryIso_tuple k _ hv

theorem ordinary_represents (x : Space K M) (hx : x ≠ 0) (z : Projectivization ℂ (Values k 0)) :
    (projectiveMap p hp (Projectivization.mk ℂ x hx)).map (ordinaryEquiv k) = some z ↔
      ∃ h : sourcePoint x hx ∈ domain p hp,
        ordinaryIntegralMap p hp ⟨sourcePoint x hx,h⟩ = (ordinaryClosedEquiv k z).val := by
  obtain ⟨w,rfl⟩ := (ordinaryEquiv k).surjective z
  rw [← Option.map_some,Option.map_inj_right (f := ordinaryEquiv k)
    (fun _ _ e => (ordinaryEquiv k).injective e),
    represents,ordinaryClosed_commutes]
  refine exists_congr fun h => ?_
  exact (Scheme.homeoOfIso (ordinaryIso k)).injective.eq_iff.symm

end NcCubic.Paper.Fibres.Weighted
