/- The reduced induced scheme of a locally closed subset, over the ground field.
The universal property is only asserted on reduced test schemes. -/
module
public import NcCubic.PaperRelativePGLScaleDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.ReducedInducedLocallyClosed
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit TopologicalSpace
open Stacks.ZariskiAndSeparation.ReducedInducedLocallyClosed
variable {X T : Over Base} (S : Set X.left) (h : IsLocallyClosed S)

def obj : Over Base := Over.mk (reducedInducedInclusion S h ≫ X.hom)
def incl : obj S h ⟶ X := Over.homMk (reducedInducedInclusion S h) rfl

instance : IsReduced (obj S h).left :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal (reducedInducedClosed S h)
instance : IsImmersion (incl S h).left :=
  inferInstanceAs (IsImmersion ((reducedInducedIdealSheaf S h).subschemeι ≫
    (reducedInducedOpen S h).ι))
instance : Mono (incl S h) := by
  constructor
  intro T x y e
  apply Over.OverMorphism.ext
  exact (cancel_mono (incl S h).left).mp (congrArg Over.Hom.left e)

theorem range_incl : Set.range (incl S h).left = S := by
  change Set.range ((reducedInducedIdealSheaf S h).subschemeι ≫
    (reducedInducedOpen S h).ι) = S
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
    reducedInducedIdealSheaf,Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
  change Subtype.val '' (Subtype.val ⁻¹' S : Set (coborder S)) = S
  rw [Set.image_preimage_eq_inter_range,Subtype.range_val,Set.inter_eq_left.mpr subset_coborder]

theorem exists_lift [IsReduced T.left] (f : T ⟶ X) (hf : Set.range f.left ⊆ S) :
    ∃! g : T ⟶ obj S h, g ≫ incl S h = f := by
  let U := reducedInducedOpen S h
  have hu : Set.range f.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact hf.trans subset_coborder
  let g := IsOpenImmersion.lift U.ι f.left hu
  have he : g ≫ U.ι = f.left := IsOpenImmersion.lift_fac _ _ _
  have hs : Set.range g ⊆ ((reducedInducedIdealSheaf S h).support : Set U.toScheme) := by
    rw [reducedInducedIdealSheaf,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rintro _ ⟨t,rfl⟩
    apply hf
    exact ⟨t,congrArg (fun a : T.left ⟶ X.left => a t) he.symm⟩
  obtain ⟨k,hk⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    (reducedInducedIdealSheaf S h) g).mpr hs
  have hfac : k ≫ reducedInducedInclusion S h = f.left := by
    rw [reducedInducedInclusion,← Category.assoc,hk]
    exact he
  let v : T ⟶ obj S h := Over.homMk k (by
    change k ≫ reducedInducedInclusion S h ≫ X.hom = T.hom
    rw [← Category.assoc,hfac,Over.w])
  have hv : v ≫ incl S h = f := Over.OverMorphism.ext hfac
  exact ⟨v,hv,fun _ e => (cancel_mono _).mp (e.trans hv.symm)⟩

def lift [IsReduced T.left] (f : T ⟶ X) (hf : Set.range f.left ⊆ S) : T ⟶ obj S h :=
  (exists_lift S h f hf).exists.choose

theorem lift_incl [IsReduced T.left] (f : T ⟶ X) (hf : Set.range f.left ⊆ S) :
    lift S h f hf ≫ incl S h = f := (exists_lift S h f hf).exists.choose_spec

theorem locallyFinite [LocallyOfFiniteType X.hom] : LocallyOfFiniteType (obj S h).hom := by
  rw [← Over.w (incl S h)]
  infer_instance

theorem irreducible (hi : IsIrreducible S) : IrreducibleSpace (obj S h).left := by
  have he := (incl S h).left.isEmbedding.toHomeomorph
  exact he.irreducibleSpace_iff.mpr (Subtype.irreducibleSpace (by rw [range_incl]; exact hi))

theorem dimension : topologicalKrullDim (obj S h).left = topologicalKrullDim S := by
  rw [(incl S h).left.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,range_incl]

end NcCubic.Paper.RelativePGL.Stratum
