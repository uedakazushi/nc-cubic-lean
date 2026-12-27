/- Pull the chart back along a slice whose reach to the object
scheme is étale and surjective. Only the two indicated morphisms
of the presentation are used to check the chart. -/
module
public import NcCubic.StackQuotientChartTransfer

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    {Y : BasedCategory.{1,1} (BigFppfOver C S hS)}
    {R U Z D : BigFppfOver C S hS}
    (s t : R ⟶ U) (π : fibredCategory C S hS (yoneda.obj U) ⟶ X)

theorem dm_of_sliced_chart (e : StacksRepresentableCFG.EquivalenceOver Y.p X.val.p)
    (hX : IsAlgebraicStack.{0,0} C S hS X.val) (hπ : LocalLifts π)
    (hr : ∃ α, Nonempty (Bicategory.IsTwoFibreProduct
      (relation (yoneda.map s) (yoneda.map t) π α)))
    {a : D ⟶ R} {b : D ⟶ Z} {i : Z ⟶ U} (hs : IsPullback a b s i)
    (hf : Etale ((BigFppfOver.toScheme C S hS).map (a ≫ t)))
    (he : Surjective ((BigFppfOver.toScheme C S hS).map (a ≫ t))) :
    IsDeligneMumfordStackUniv.{0,0} C S hS Y := by
  obtain ⟨α,⟨hα⟩⟩ := hr
  exact dm_of_chart_over (X := X) (Y := Y) e hX (T := Z) (represented i ≫ π)
    (surjective_slice s t π α hπ hα hs he)
    (check_slice s t π α hπ hα hs (Space.etaleMorphisms C S hS)
      ((Space.isEtale_yoneda_map_iff C S hS (a ≫ t)).mpr hf))

end NcCubic.Paper.StackQuotient.Charts
