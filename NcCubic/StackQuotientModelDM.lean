/- DM criteria using small algebraic models, without making
any particular choice of model in the conclusion. -/
module
public import NcCubic.StackQuotientEtaleDM
public import NcCubic.StackQuotientCoverDM
public import NcCubic.StackQuotientFiniteModel

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Suitable
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (H : Suitable C G)

theorem dm_of_etale (ha : H.HasModel) (hs : Etale G.source.left) : H.DM := by
  obtain ⟨X,⟨e⟩⟩ := ha
  exact Charts.dm_of_etale H (X := X.val) e X.property hs

theorem dm_of_cover (ha : H.HasModel) (u : Slice.Cover H) : H.DM := by
  obtain ⟨X,⟨e⟩⟩ := ha
  exact Charts.dm_of_cover H (X := X.val) e u X.property

theorem finiteTypeDM_of_cover (ha : H.HasModel) (hf : H.FiniteModels) (u : Slice.Cover H) :
    H.FiniteTypeDM :=
  ⟨H.dm_of_cover ha u, ha, hf⟩

end NcCubic.Paper.StackQuotient.Suitable
