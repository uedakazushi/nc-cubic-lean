/- Zariski-local sections give epimorphisms of sheaves on every
big fppf site containing the two schemes. -/
module
public import NcCubic.PaperRelativePGLSections
public import NcCubic.StackQuotientRealization
public import StacksFrontier.AlgebraicGeometry.Spaces.Representability
public import Mathlib.CategoryTheory.Sites.LocallySurjective

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme
open AlgebraicGeometry.Space (siteToOver schemeSiteObject schemeSiteMap)
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {U V : Over Base}

theorem Splits.locally_surjective {p : U ⟶ V} (h : Splits p)
    (hb : C.Contains Base) (hu : C.Contains U.left) (hv : C.Contains V.left) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology C Base hb)
      (yoneda.map (schemeSiteMap C hb hu hv p)) := by
  constructor
  intro T y
  change T ⟶ schemeSiteObject C hb hv at y
  let A := siteToOver C hb
  let R := A.obj T
  choose W hw z hz using h R (A.map y)
  have hr : C.Contains R.left := T.left.property
  have hc (t : R.left) : C.Contains (openObject (X := R) (W t)).left :=
    Scheme.size_lt_of_isOpenImmersion (W t).ι hr
  let Z (t : R.left) := schemeSiteObject C hb (hc t)
  let f (t : R.left) : Z t ⟶ T := schemeSiteMap C hb (hc t) hr (inc (W t))
  have hs : Sieve.ofArrows Z f ∈ BigFppfOver.topology C Base hb T :=
    BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion C Base hb f
      (fun t => inferInstanceAs (IsOpenImmersion (W t).ι)) (fun t => ⟨t,⟨⟨t,hw t⟩,rfl⟩⟩)
  apply (BigFppfOver.topology C Base hb).superset_covering _ hs
  rw [Sieve.ofArrows,Sieve.generate_le_iff]
  rintro _ _ ⟨t⟩
  refine ⟨schemeSiteMap C hb (hc t) hu (z t),?_⟩
  apply A.map_injective
  exact hz t

end NcCubic.Paper.RelativePGL
