/- If a family of affine coordinates is constant on each member of
an open cover of a connected component, that component is just a point. -/
module
public import NcCubic.LiftingComponents
public import NcCubic.LiftingAffine

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Geometry.AffineSmoothness
variable {X Y : Scheme} (f : X ⟶ pt) (i : Y ⟶ X) {U : X.Opens} {V : Y.Opens}

theorem const_spec (hU : IsAffineOpen U) (h : V ≤ i ⁻¹ᵁ U)
    (hc : ∀ a : Γ(X,U), ∃ c, i.appLE U V h a = coefficientMap (i ≫ f) V c)
    {y z : Y} (hy : y ∈ V) (hz : z ∈ V) : i y ⤳ i z := by
  rw [specializes_iff_forall_open]
  intro s hs hzs
  obtain ⟨r,hr,hrz⟩ := hU.exists_basicOpen_le (V := ⟨s,hs⟩) ⟨_,hzs⟩ (h hz)
  have he := Scheme.basicOpen_appLE i V U h r
  obtain ⟨c,hc⟩ := hc r
  rw [hc] at he
  have hm : z ∈ Y.basicOpen (coefficientMap (i ≫ f) V c) := he.symm ▸ ⟨hz,hrz⟩
  have hne : c ≠ 0 := by
    rintro rfl
    rw [map_zero,Scheme.basicOpen_zero] at hm
    exact hm
  rw [Y.basicOpen_of_isUnit ((isUnit_iff_ne_zero.mpr hne).map _)] at he
  exact hr (show y ∈ V ⊓ i ⁻¹ᵁ X.basicOpen r from he ▸ hy).2

theorem const_singleton [IsClosedImmersion i] (hU : IsAffineOpen U) (h : V ≤ i ⁻¹ᵁ U)
    (hc : ∀ a : Γ(X,U), ∃ c, i.appLE U V h a = coefficientMap (i ≫ f) V c) :
    (V : Set Y).Subsingleton := by
  intro y hy z hz
  apply i.isClosedEmbedding.injective
  exact ((const_spec f i hU h hc hy hz).antisymm (const_spec f i hU h hc hz hy)).eq

theorem collapse [IsClosedImmersion i] [LocallyConnectedSpace Y]
    {ι : Type} (W : ι → X.Opens) (hU : ∀ j, IsAffineOpen (W j)) (hw : iSup W = ⊤)
    (x : Y) (hc : ∀ j, let V := piece x ⊓ i ⁻¹ᵁ W j
      ∀ a : Γ(X,W j), ∃ c, i.appLE (W j) V inf_le_right a = coefficientMap (i ≫ f) V c) :
    (connectedComponent x).Subsingleton := by
  apply (isPreconnected_connectedComponent.isDiscrete_iff_subsingleton).mp
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show i y ∈ iSup W from hw.symm ▸ trivial)
  let V := piece x ⊓ i ⁻¹ᵁ W j
  have hv : y ∈ V := ⟨hy,hj⟩
  have he := const_singleton f i (hU j) (V := V) inf_le_right (hc j)
  exact ⟨V,V.isOpen,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hv,hy⟩,fun _ ha => he ha.1 hv⟩⟩

theorem coordinates_constant {ι : Type} [Algebra ℂ Γ(X,U)] (h : V ≤ i ⁻¹ᵁ U)
    (b : Frame Γ(X,U) ι) (hbase : ∀ c, algebraMap ℂ Γ(X,U) c = coefficientMap f U c)
    (hb : ∀ j, ∃ c, i.appLE U V h (b.x j) = coefficientMap (i ≫ f) V c) :
    ∀ a : Γ(X,U), ∃ c, i.appLE U V h a = coefficientMap (i ≫ f) V c := by
  intro a
  have ha : a ∈ Algebra.adjoin ℂ (Set.range b.x) := b.gen.symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨j,rfl⟩ := ha; exact hb j
  | algebraMap c =>
    refine ⟨c,?_⟩
    rw [hbase]
    exact (congrArg (res h) (pull_const f i U c)).trans (res_const _ _ _)
  | add a b _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨c+d,by rw [map_add,hc,hd,map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨c*d,by rw [map_mul,hc,hd,map_mul]⟩

end NcCubic.Paper.Lifting
