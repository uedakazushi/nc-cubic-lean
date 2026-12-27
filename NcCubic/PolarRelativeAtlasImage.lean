/- For a cartesian square with a discrete fibration on the right,
the image of the upper map on stack points is the inverse image
of the image of the lower map. -/
module
public import NcCubic.PolarRelativeCartesian
public import NcCubic.PolarRelativeAtlasPoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit
variable {C : BigFppfSite.{0}} {W X Y Z : GroupoidScheme Base}
  (hW : Suitable C W) (hX : Suitable C X) (hY : Suitable C Y) (hZ : Suitable C Z)
  {f : W.Hom X} {p : W.Hom Y} {q : X.Hom Z} {g : Y.Hom Z}

theorem mapPoints_comm (s : Cartesian f p q g) (w : hW.points) :
    mapPoints hX hZ q (mapPoints hW hX f w) =
      mapPoints hY hZ g (mapPoints hW hY p w) := by
  obtain ⟨u,rfl⟩ := hW.atlas_onto w
  rw [map_atlas,map_atlas,map_atlas,map_atlas,← Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply,s.objects.w]

theorem mapPoints_range (s : Cartesian f p q g) (hq : SourceCartesian q) :
    Set.range (mapPoints hW hX f) =
      (mapPoints hX hZ q) ⁻¹' Set.range (mapPoints hY hZ g) := by
  ext a
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(mapPoints_comm hW hX hY hZ s w).symm⟩
  rintro ⟨b,he⟩
  obtain ⟨x,rfl⟩ := hX.atlas_onto a
  obtain ⟨y,rfl⟩ := hY.atlas_onto b
  rw [map_atlas,map_atlas] at he
  obtain ⟨z,hz,ht⟩ := (hZ.atlas_fibres _ _).mp he.symm
  obtain ⟨v,hv,hs⟩ := Scheme.exists_preimage_of_isPullback hq z x hz
  have hv' : q.mapObjects.left (X.target.left v) = g.mapObjects.left y := by
    rw [← Scheme.Hom.comp_apply,← q.map_target_left,Scheme.Hom.comp_apply,hv,ht]
  obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback s.objects (X.target.left v) y hv'
  refine ⟨hW.atlas w,?_⟩
  rw [map_atlas,hw]
  exact ((hX.atlas_fibres _ _).mpr ⟨v,hs,rfl⟩).symm

end NcCubic.Paper.RelativeFibre
