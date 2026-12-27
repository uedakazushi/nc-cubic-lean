/- Irreducibility of fibres of an open groupoid atlas whose source
has geometrically irreducible fibres. -/
module
public import NcCubic.PaperRelativeSchemePresentation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit StackQuotient
variable (G : Stacks.Groupoids.GroupoidScheme Base)

theorem orbit_fibres (hs : Smooth G.source.left)
    (hg : GeometricallyIrreducible G.source.left) (y : Orbit G) :
    IsPreirreducible (proj G ⁻¹' {y}) := by
  obtain ⟨x,rfl⟩ := surjective_proj G y
  have e : proj G ⁻¹' {proj G x} = G.target.left '' (G.source.left ⁻¹' {x}) := by
    ext t
    change proj G t = proj G x ↔ ∃ z, G.source.left z = x ∧ G.target.left z = t
    rw [eq_comm,proj_eq]
  rw [e]
  exact ((G.source.left.isIrreducible_preimage G.source.left.isOpenMap
    isIrreducible_singleton).image _ G.target.left.continuous.continuousOn).isPreirreducible

end NcCubic.Paper.RelativeScheme
