/- Connected quasi-compact smooth schemes over a field are integral.
Use smooth ascent of normality and the Noetherian normal decomposition
directly, as in the pinned StacksFrontier/AlgebraicGeometry/Variety/Smooth/
ConnectedIrreducible.lean and GroupScheme/OverField/AmpleSmoothIrreducible.lean
(Apache-2.0), to avoid the unrelated group-scheme imports. -/
module

public import StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.NoetherianNormalDecomposition
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal

@[expose] public section
namespace NcCubic.Paper.ResidualZero
open AlgebraicGeometry CategoryTheory

universe u

theorem integral_of_smooth_connected {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace Y] [CompactSpace Y] :
    IsIntegral Y := by
  have : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  have h : IsNormal Y := isNormal_of_smooth f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian Y := ⟨⟩
  have : IrreducibleSpace Y := irreducibleSpace_of_isNormal_of_connectedSpace Y h
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

end NcCubic.Paper.ResidualZero
