/- Smooth connected complex projective schemes are integral. Their tangent
sheaf is coherent since the relative differentials are quasi-coherent
of finite type and the source is locally Noetherian. -/
module
public import NcCubic.PaperHomogeneousFields
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.NoetherianNormalDecomposition
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.InternalHomLocalKernel.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

include f in
theorem integral [Smooth f] [ConnectedSpace X] [CompactSpace X] : IsIntegral X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := ⟨⟩
  have h : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field f)
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨irreducibleSpace_of_isNormal_of_connectedSpace X h,inferInstance⟩

theorem coherent [LocallyOfFiniteType f] : (tangentSheaf f).IsCoherent := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let M := Scheme.Hom.relativeDifferentials f
  have : M.IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentials f
  have : M.IsFiniteType := Scheme.Hom.isFiniteType_relativeDifferentials f
  have hM : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType M
  exact Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf M hM

end NcCubic.Paper.Homogeneous
