/- Independent global vector fields from transitivity on complex points.
Neither smoothness nor a group law on the parameter scheme is needed. -/
module
public import NcCubic.PaperHomogeneousOrbit
public import NcCubic.PaperHomogeneousRational

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous.Family
open AlgebraicGeometry CategoryTheory Geometry VectorFields
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
variable (F : Family g f)

theorem fields_of_rational [IsIntegral X] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [QuasiCompact g]
    (x : Point f ℂ) (ht : F.RationalTransitive x) (hdim : 2 ≤ topologicalKrullDim X) :
    ∃ D E : Fields f, Independent D E := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨U,hU⟩ := x.affine_neighborhood
  let : Nonempty U.val :=
    ⟨⟨x.hom (Classical.arbitrary (PrimeSpectrum ℂ)),hU (TopologicalSpace.Opens.mem_top _)⟩⟩
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  let : Algebra.FiniteType ℂ Γ(X,U.val) := Point.finiteType f U
  obtain ⟨W,hw⟩ := F.dominant_chart x U ht
  let : Algebra ℂ Γ(Y,W.val.val) := (AffineSmoothness.coefficientMap g W.val.val).toAlgebra
  let : Algebra.FiniteType ℂ Γ(Y,W.val.val) := Point.finiteType g W.val
  let s := Point.universal g W.val
  let v := (F.orbit x s).algValue U.val W.property
  obtain ⟨K,k,alg,e,hi⟩ := field_rep v hw
  obtain ⟨a,b,d,d',ha,hb,ha',hb'⟩ := independent (e.comp v) hi (hdim.trans (Point.dimension_le f U))
  obtain ⟨ξ,η,h0,h1,h2,h3,h4⟩ := arcs e (v a) (v b) d d' ha hb ha' hb'
  exact ⟨_,_,F.fields_of_arcs x s U W.property a b ξ η h0 h1 h2 h3 h4⟩

end NcCubic.Paper.Homogeneous.Family
