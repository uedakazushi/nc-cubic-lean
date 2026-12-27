/- The scheme-level slicing input of Tag 06N3, applied to our
specific groupoid. No hypothesis on the stack diagonal is required. -/
module
public import NcCubic.StackQuotientSliceCover
public import NcCubic.StackQuotientPair
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.EtaleSliceCover

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
variable {C : BigFppfSite.{0}} (H : Suitable C G)

theorem exists_cover (hs : Smooth G.source.left) (hu : Unramified (absolutePair G)) :
    Nonempty (Cover H) := by
  have ht := smooth_target G hs
  obtain ⟨Z,P,ι,hZ,-,h⟩ :=
    Stacks.AlgebraicGeometry.exists_etale_slice_cover_of_unramified_pair C H.arrows
      H.objects G.source.left G.target.left
      (fun e => Unramified.unramifiedAt (f := absolutePair G) e)
  exact cover_of_local H ht ι hZ h

end NcCubic.Paper.StackQuotient.Slice
