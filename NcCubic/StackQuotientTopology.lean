/- Stacks 04Y8 with the universe of the target left free. Openness
is tested on every map from an algebraic space, hence also on the
charts over schemes obtained by taking all sections of these spaces. -/
module
public import NcCubic.StackQuotientCompare

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Tests
open AlgebraicGeometry AlgebraicGeometry.Stack CategoryTheory Opposite
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
universe v t v' t'
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
  {X : BasedCategory.{v,t} (BigFppfOver B S hS)}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
  (hX : X.p.IsFiberedInGroupoids) (a : (fibredCategory B S hS F).val ⥤ᵇ X)

attribute [local instance] Space.pointTopology

abbrev Charts (X : BasedCategory.{v,t} (BigFppfOver B S hS)) :=
  Σ E : AlgebraicSpaces B S hS, (fibredCategory B S hS E.obj).val ⥤ᵇ X

@[instance_reducible] def topology : TopologicalSpace (Stack.points B S hS X hX) :=
  ⨆ c : Charts X, TopologicalSpace.coinduced (onPoints hX c.2) (Space.pointTopology B S hS c.1.obj)

theorem open_iff (D : Set (Stack.points B S hS X hX)) :
    @IsOpen _ (topology hX) D ↔
    ∀ c : Charts X, IsOpen (onPoints hX c.2 ⁻¹' D) := by
  rw [topology,isOpen_iSup_iff]
  simp only [isOpen_coinduced]

theorem continuous (hF : IsAlgebraicSpace B S hS F) :
    @Continuous _ _ (Space.pointTopology B S hS F) (topology hX) (onPoints hX a) :=
  continuous_def.mpr fun D hD => (open_iff hX D).mp hD ⟨⟨F,hF⟩,a⟩

theorem open_of_tests (D : Set (Stack.points B S hS X hX))
    (h : ∀ (c : Charts X) (U : BigFppfOver B S hS) (s : c.1.obj.obj (op U)),
      IsOpen (evaluate hX c.2 s ⁻¹' D)) : @IsOpen _ (topology hX) D := by
  apply (open_iff hX D).mpr
  intro c
  apply (Space.isOpen_pointTopology_iff B S hS _).mpr
  intro U f
  obtain ⟨s,rfl⟩ := yonedaEquiv.symm.surjective f
  exact (Space.isOpen_yoneda_iff_isSchemeOpen B S hS U _).mp (h c U s)

end NcCubic.Paper.StackQuotient.Tests
