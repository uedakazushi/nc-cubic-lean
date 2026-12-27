/- Topology of the quotient of a saturated locally closed stratum.
The image of the restricted atlas is equipped with the subspace topology. -/
module
public import NcCubic.PaperRelativePGLReducedAction
public import NcCubic.StackQuotientChart
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme StackQuotient
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {G X : Over Base} [GrpObj G] {a : PointAction G X}
  (S : Set X.left) (h : IsLocallyClosed S)
  (hs : Smooth G.hom) (ht : Stable S a)
  {Y : Type*} [TopologicalSpace Y] {q : X.left → Y} (hq : Chart a.groupoid q)

include hq in
theorem stable_of_saturated (hsat : q ⁻¹' (q '' S) = S) : Stable S a := by
  intro z
  have he : q (a.groupoid.source.left z) = q (a.groupoid.target.left z) :=
    (hq.fibres _ _).mpr ⟨z,rfl,rfl⟩
  rw [← hsat,Set.mem_preimage,Set.mem_preimage,he]

include hq ht in
theorem saturated : q ⁻¹' (q '' S) = S := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro _ ⟨x,hx,e⟩
  obtain ⟨z,hx',rfl⟩ := (hq.fibres _ _).mp e
  exact (ht z).mp (hx'.symm ▸ hx)

def project (q : X.left → Y) : (obj S h).left → q '' S :=
  fun x => ⟨q ((incl S h).left x),_,(range_incl S h).le ⟨x,rfl⟩,rfl⟩

include hq ht in
theorem open_project : IsOpenMap (project S h q) := by
  intro U hU
  obtain ⟨V,hV,rfl⟩ := (incl S h).left.isEmbedding.isInducing.isOpen_iff.mp hU
  have e : project S h q '' ((incl S h).left ⁻¹' V) = Subtype.val ⁻¹' (q '' V) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx,rfl⟩
    · rintro ⟨x,hx,he⟩
      have hx' : x ∈ S := by
        rw [← saturated S ht hq]
        rw [Set.mem_preimage,he]
        exact y.property
      obtain ⟨z,rfl⟩ := (range_incl S h).ge hx'
      exact ⟨z,hx,Subtype.ext he⟩
  rw [e]
  exact (hq.openMap V hV).preimage continuous_subtype_val

include hq in
theorem chart : Chart (action S h a hs ht).groupoid (project S h q) := by
  let b := action S h a hs ht
  let f := (embedding S h a hs ht).hom
  refine ⟨(hq.continuous.comp (incl S h).left.continuous).subtype_mk _,
    open_project S h ht hq,?_,?_⟩
  · rintro ⟨_,x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := (range_incl S h).ge hx
    exact ⟨z,rfl⟩
  intro x y
  rw [Subtype.ext_iff]
  change q ((incl S h).left x) = q ((incl S h).left y) ↔ _
  rw [hq.fibres]
  constructor
  · rintro ⟨z,hx,hy⟩
    obtain ⟨w,hw,hw'⟩ := Scheme.exists_preimage_of_isPullback (square S h a hs ht) z x hx
    refine ⟨w,hw',?_⟩
    apply (incl S h).left.isEmbedding.injective
    change f.mapObjects.left (b.groupoid.target.left w) = _
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,← f.map_target,
      Over.comp_left,Scheme.Hom.comp_apply]
    exact (congrArg a.groupoid.target.left hw).trans hy
  · rintro ⟨z,rfl,rfl⟩
    refine ⟨f.mapArrows.left z,?_,?_⟩
    · rw [← Scheme.Hom.comp_apply,← Over.comp_left,f.map_source,Over.comp_left,
        Scheme.Hom.comp_apply]
      rfl
    · rw [← Scheme.Hom.comp_apply,← Over.comp_left,f.map_target,Over.comp_left,
        Scheme.Hom.comp_apply]
      rfl

end NcCubic.Paper.RelativePGL.Stratum
