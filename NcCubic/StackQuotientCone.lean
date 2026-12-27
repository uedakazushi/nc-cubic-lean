/- A comparison equivalence with the canonical 2-product, together
with its two projections, supplies a 2-cartesian relation square. -/
module
public import NcCubic.StackQuotientPasting
public import StacksFrontier.CategoryTheory.TwoFibreProduct.IsTwoFibreProductOfEquivalence

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
open CatFiberedInGroupoids Bicategory
variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
  {R U : (BigFppfOver C S hS)ᵒᵖ ⥤ Type}
  (s t : R ⟶ U) (π : fibredCategory C S hS U ⟶ X)

abbrev square := twoFibreProductSquare.{0,0,1,1} π π

theorem of_comparison
    (k : fibredCategory C S hS R ⟶ (square π).pt)
    (hk : k.hom.toFunctor.IsEquivalence)
    (a : (associatedMap C S hS s).1 ≅ k ≫ (square π).fst)
    (b : (associatedMap C S hS t).1 ≅ k ≫ (square π).snd) :
    ∃ α, Nonempty (IsTwoFibreProduct (relation s t π α)) := by
  let u := whiskerRightIso a π ≪≫ associator k (square π).fst π ≪≫
    whiskerLeftIso k (square π).iso ≪≫ (associator k (square π).snd π).symm ≪≫
    (whiskerRightIso b π).symm
  let f : TwoCommSq.PreHom (relation s t π u) (square π) :=
    { hom := k
      isoFst := a
      isoSnd := b
      compat := by
        change u.hom ≫ (whiskerRightIso b π).hom ≫ (associator k (square π).snd π).hom =
          (whiskerRightIso a π).hom ≫ (associator k (square π).fst π).hom ≫
            (whiskerLeftIso k (square π).iso).hom
        simp only [u,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,
          Iso.inv_hom_id,Category.comp_id] }
  exact ⟨u,⟨isTwoFibreProduct_of_isEquivalence_to
    (isTwoFibreProduct_twoFibreProductSquare.{0,0,1,1} π π) f hk⟩⟩

end NcCubic.Paper.StackQuotient.Charts
