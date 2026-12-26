/- Constant sections extend canonically across a thickening. -/
module
public import NcCubic.LiftingComponents
public import NcCubic.LiftingAffine

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory
open Geometry.AffineSmoothness Scheme.IdealSheafData
variable {X : Scheme}

theorem Piecewise.values [LocallyConnectedSpace X] {f : X ⟶ pt} {s : Γ(X,⊤)}
    (h : Piecewise f s) : ∃ c : ConnectedComponents X → ℂ,
    ∀ x : X, atOpen (piece x) s = coefficientMap f (piece x) (c (ConnectedComponents.mk x)) := by
  choose v hv using h
  choose a ha using (ConnectedComponents.surjective_coe (α := X))
  refine ⟨v ∘ a,fun x => ?_⟩
  have he : piece x = piece (a (ConnectedComponents.mk x)) :=
    SetLike.coe_injective (ConnectedComponents.coe_eq_coe.mp (ha _).symm)
  rw [he]
  exact hv _

variable {Y : Scheme} (i : Y ⟶ X)

theorem pull_piece [LocallyConnectedSpace X] [LocallyConnectedSpace Y] (y : Y)
    (f : X ⟶ pt) (s : Γ(X,⊤)) (c : ℂ)
    (hc : atOpen (piece (i y)) s = coefficientMap f (piece (i y)) c) :
    atOpen (piece y) (i.appTop s) = coefficientMap (i ≫ f) (piece y) c := by
  have h : piece y ≤ i ⁻¹ᵁ piece (i y) :=
    fun z hz => i.continuous.image_connectedComponent_subset y ⟨z,hz,rfl⟩
  rw [← res_atOpen h,atOpen_pull,hc,pull_const,res_const]

theorem extend [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
    (f : X ⟶ pt) [IsClosedImmersion i] (hi : Function.Surjective i)
    {s : Γ(Y,⊤)} (hs : Piecewise (i ≫ f) s) :
    ∃ t : Γ(X,⊤), Piecewise f t ∧ i.appTop t = s := by
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective hi
  obtain ⟨c,hc⟩ := hs.values
  obtain ⟨t,ht,_⟩ := constants f (c ∘ e.symm.continuous.connectedComponentsMap)
  refine ⟨t,fun x => ⟨_,ht x⟩,?_⟩
  apply section_ext _ piece_cover
  intro y
  have he : e.symm (i y) = y := e.symm_apply_apply y
  have h := pull_piece i y f t _ (ht (i y))
  change _ = coefficientMap (i ≫ f) (piece y) (c (ConnectedComponents.mk (e.symm (i y)))) at h
  rw [he] at h
  exact h.trans (hc y).symm

theorem Rep.pull {I J : X.IdealSheafData} (h : I ≤ J) {s : Sec I}
    {U : X.Opens} {a : Γ(X,U)} (ha : Rep I s a) :
    Rep J ((inclusion h).appTop s) a := by
  unfold Rep
  rw [← inclusion_subschemeι h,Scheme.Hom.comp_app]
  exact (congrArg (fun r => (inclusion h).app (I.subschemeι ⁻¹ᵁ U) r) ha).trans
    (atOpen_pull (inclusion h) _ s).symm

theorem surj_incl {I J : X.IdealSheafData} (h : I ≤ J) (he : I.support = J.support) :
    Function.Surjective (inclusion h) := by
  intro x
  have hx : I.subschemeι x ∈ Set.range J.subschemeι := by
    rw [J.range_subschemeι,← he,← I.range_subschemeι]
    exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := hx
  refine ⟨y,I.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply,inclusion_subschemeι]
  exact hy

theorem positive_image [IsClosedImmersion i] (hi : Function.Surjective i)
    (hd : ∀ x : Y, (connectedComponent x).Nontrivial) :
    ∀ x : X, (connectedComponent x).Nontrivial := by
  intro x
  obtain ⟨y,rfl⟩ := hi x
  exact ((hd y).image i.isClosedEmbedding.injective).mono
    (i.continuous.image_connectedComponent_subset y)

end NcCubic.Paper.Lifting
