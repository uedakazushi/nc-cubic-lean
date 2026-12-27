/- An affine frame above a prescribed point of a site object.  The open
subscheme still belongs to the chosen big fppf site. -/
module
public import NcCubic.PaperRelativeSiteFrames

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Stack RelativeFibre.Descent
open CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open SchemeOrbit RelativeScheme RelativePGL Stacks.Groupoids
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {U V : Over Base}
    {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
    (D : Framing a p) (h : StackQuotient.Suitable C D.action.groupoid)

local notation "P" => BigFppfOver.toScheme C Base h.base
local notation "A" => Space.siteToOver C h.base

variable {W : BigFppfOver C Base h.base}

theorem affine_frame (v : W ⟶ h.objectSite) (w : (P).obj W) :
    ∃ (Z : BigFppfOver C Base h.base) (j : Z ⟶ W), IsAffine ((P).obj Z) ∧ IsOpenImmersion ((P).map j) ∧
      w ∈ Set.range ((P).map j) ∧ ∃ x : (A).obj Z ⟶ U,
        atSite D h (T := (A).obj Z) Z.left.property x = j ≫ v := by
  let R := (A).obj W
  let q : R ⟶ V := (A).map v
  obtain ⟨O,hw,hO,d,hd⟩ := D.neighborhood q w
  have : IsAffine (openObject (X := R) O).left := hO
  obtain ⟨x,hx⟩ := D.lifts _ (inc O ≫ q) d hd
  have hr : C.Contains R.left := W.left.property
  have hc : C.Contains (openObject (X := R) O).left :=
    Scheme.size_lt_of_isOpenImmersion O.ι hr
  let Z := Space.schemeSiteObject C h.base hc
  let j : Z ⟶ W := Space.schemeSiteMap C h.base hc hr (inc O)
  refine ⟨Z,j,hO,inferInstanceAs (IsOpenImmersion O.ι),⟨⟨w,hw⟩,rfl⟩,x,?_⟩
  apply (A).map_injective
  exact hx

end NcCubic.Paper.RelativeArrows.Families
