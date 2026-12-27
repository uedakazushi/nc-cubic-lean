/- Krull dimensions after base change of a frame projection.
A nonempty affine open in one coefficient chart suffices because
its inverse image is nonempty and the total space is irreducible. -/
module
public import NcCubic.PaperRelativePGLRestricted
public import NcCubic.PaperRelativePGLScaleDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Framing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
variable {N : ℕ} [NeZero N] {U V : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
  (D : Framing a p) (c : CoordinatesLaw D) [LocallyOfFiniteType V.hom]
include c

theorem base_change_dimension {Z : Scheme.{0}} (i : Z ⟶ V.left) [LocallyOfFiniteType i]
    [IrreducibleSpace Z] :
    topologicalKrullDim (pullback p.left i : Scheme.{0}) = topologicalKrullDim Z + 1 := by
  have := D.smooth c
  have := SmoothOfRelativeDimension.smooth 1 p.left
  have := D.geometric c
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  obtain ⟨d,hd⟩ := D.cover (i z)
  obtain ⟨W,hW,hz,hw⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ i ⁻¹ᵁ D.chart d from hd)
  obtain ⟨w,h⟩ := D.change_trivialization c d hw
  let r := pullback.snd p.left i
  have : IrreducibleSpace (pullback p.left i : Scheme.{0}) :=
    GeometricallyIrreducible.irreducibleSpace r r.isOpenMap
  have : Nonempty (W : Set Z) := ⟨⟨z,hz⟩⟩
  have : IrreducibleSpace W.toScheme :=
    W.isOpen.isOpenEmbedding_subtypeVal.irreducibleSpace
  have : IsAffine W.toScheme := hW
  obtain ⟨t,ht⟩ := r.surjective z
  have : Nonempty (r ⁻¹ᵁ W).toScheme := ⟨⟨t,show r t ∈ W by rw [ht]; exact hz⟩⟩
  rw [← dimension_open (m := r ≫ i ≫ V.hom) (r ⁻¹ᵁ W).ι,
    ← dimension_open (m := i ≫ V.hom) W.ι]
  exact scale_dimension h

theorem closed_dimension {C : Set V.left} (hc : IsClosed C) (hi : IsIrreducible C) :
    topologicalKrullDim (p.left ⁻¹' C) = topologicalKrullDim C + 1 := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := V.left) ⟨C,hc⟩
  let i := I.subschemeι
  have hr : Set.range i = C := I.range_subschemeι.trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have he := i.isClosedEmbedding.isEmbedding.toHomeomorph
  have hr' : IsIrreducible (Set.range i) := hr.symm ▸ hi
  have : IrreducibleSpace I.subscheme := he.irreducibleSpace_iff.mpr
    (Subtype.irreducibleSpace hr')
  have hp := (pullback.fst p.left i).isClosedEmbedding.isEmbedding.toHomeomorph
  have hm := D.base_change_dimension c i
  rw [hp.isHomeomorph.topologicalKrullDim_eq,he.isHomeomorph.topologicalKrullDim_eq,
    Scheme.Pullback.range_fst,hr] at hm
  exact hm

end NcCubic.Paper.RelativePGL.Framing
