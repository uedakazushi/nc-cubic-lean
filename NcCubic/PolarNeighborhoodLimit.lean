/- Equality of morphisms over a stalk descends to an affine open
neighbourhood of the point. No Noetherian condition is used. -/
module
public import StacksFrontier.AlgebraicGeometry.StalkAffineNhdsLimit.Preimage

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.Neighborhood
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CommRingCat (ofHom)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {X Y S : Scheme} (f : X ⟶ S) (s : S)

def toBase : preimageAffineOpenNhdsDiagram f s ⟶ (Functor.const _).obj S where
  app W := (f ⁻¹ᵁ W.opens).ι ≫ f
  naturality W V k := by
    change _ ≫ (f ⁻¹ᵁ V.opens).ι ≫ f = _ ≫ 𝟙 _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (preimageAffineOpenNhdsDiagram_map_ι f s k)).trans (Category.comp_id _).symm)

theorem eq_near [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ S) [LocallyOfFiniteType g]
    (a b : X ⟶ Y) (ha : a ≫ g = f) (hb : b ≫ g = f)
    (h : pullback.fst f (S.fromSpecStalk s) ≫ a = pullback.fst f (S.fromSpecStalk s) ≫ b) :
    ∃ U : S.Opens, s ∈ U ∧ (f ⁻¹ᵁ U).ι ≫ a = (f ⁻¹ᵁ U).ι ≫ b := by
  let W : AffineOpenNhds S s := Classical.arbitrary _
  let u := (f ⁻¹ᵁ W.opens).ι
  have hg {q : X ⟶ Y} (hq : q ≫ g = f) : (toBase f s).app W = (u ≫ q) ≫ g := by
    rw [Category.assoc,hq]
    rfl
  have he : (preimageSpecStalkCone f s).π.app W ≫ u ≫ a =
      (preimageSpecStalkCone f s).π.app W ≫ u ≫ b := by
    unfold u
    rw [preimageSpecStalkCone_π_app,preimageSpecStalkLeg_ι_assoc,
      preimageSpecStalkLeg_ι_assoc,h]
  obtain ⟨V,k,hk⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (preimageAffineOpenNhdsDiagram f s) (toBase f s) g (preimageSpecStalkCone f s)
    (isLimitPreimageSpecStalkCone f s) (u ≫ a) (u ≫ b) (hg ha) (hg hb) he
  refine ⟨V.opens,V.mem_opens,?_⟩
  unfold u at hk
  have hW (c : X ⟶ Y) :
      (preimageAffineOpenNhdsDiagram f s).map k ≫ (f ⁻¹ᵁ W.opens).ι ≫ c =
        (f ⁻¹ᵁ V.opens).ι ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (preimageAffineOpenNhdsDiagram_map_ι f s k))
  exact (hW a).symm.trans (hk.trans (hW b))

end NcCubic.Paper.Moving.Neighborhood
