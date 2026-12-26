/- Base change of cubic hypersurfaces on the actual schemes. The
standard open identifications use the same ratios as the family. -/
module
public import NcCubic.PaperLinearActionRatios
public import NcCubic.PaperFamilyChartBase
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Generic
public import StacksFrontier.AlgebraicGeometry.Blowup.RelativeProj

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry
open CanonicalHypersurface (embedding)
open Stacks.HomogeneousIdeal (quotientGrading quotientMk mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open CommRingCat (ofHom)
open DegreeOneChart (dehom dehom_of_mem)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  (F : Equation (n+1) A) (G : Equation (n+1) B) (e : A →+* B) (h : G.form = map e F.form)

abbrev projection : F.hypersurface ⟶ Spec (CommRingCat.of A) :=
  embedding F.form F.homogeneous ≫ projToSpecCoeff A n

abbrev over : Over (Spec (CommRingCat.of A)) := Over.mk (projection F)

abbrev chartι (i : Fin (n+1)) : Spec (CommRingCat.of (F.Chart i)) ⟶ F.hypersurface :=
  Spec.map (ofHom (F.chart_equiv i).toRingHom) ≫
    Proj.awayι _ (F.coordinate i) (F.coordinate_degree i) Nat.one_pos

instance chartEquiv_iso (i : Fin (n+1)) :
    IsIso (Spec.map (ofHom (F.chart_equiv i).toRingHom)) :=
  inferInstanceAs (IsIso (Scheme.Spec.map (F.chart_equiv i).toCommRingCatIso.hom.op))

instance chartι_open (i : Fin (n+1)) : IsOpenImmersion (chartι F i) := by
  unfold chartι
  infer_instance

theorem chartι_range (i : Fin (n+1)) : (chartι F i).opensRange = F.standardOpen i := by
  exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (ofHom (F.chart_equiv i).toRingHom))
    (Proj.awayι _ (F.coordinate i) (F.coordinate_degree i) Nat.one_pos)).trans
      (Proj.opensRange_awayι _ _ _ _)

def cover : F.hypersurface.AffineOpenCover where
  I₀ := Fin (n+1)
  X i := CommRingCat.of (F.Chart i)
  f := chartι F
  idx x := (F.standardOpen_cover x).choose
  covers x := by
    change x ∈ (chartι F _).opensRange
    rw [chartι_range]
    exact (F.standardOpen_cover x).choose_spec

theorem chartι_projection (i : Fin (n+1)) :
    chartι F i ≫ projection F = Spec.map (ofHom (algebraMap A (F.Chart i))) := by
  rw [projection,embedding,projToSpecCoeff,Proj.map_toSpecZero_assoc,chartι,
    Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  let a := (DirectSum.decompose (polyGrading A n) (C c)) 0
  have ha : (a : Form (n+1) A) = C c := DirectSum.decompose_of_mem_same _
    ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))
  change F.chart_equiv i (HomogeneousLocalization.fromZeroRingHom _ _
      ((quotientMk F.coneIdeal).gradedZeroRingHom a)) = F.chart i (C c)
  rw [← LinearAction.dehom_zero _ (F.coordinate_degree i)]
  change F.chart_equiv i (dehom _ (F.coordinate_degree i) (Ideal.Quotient.mk _ (a : Form (n+1) A))) = _
  rw [ha,F.chart_equiv_dehom]

include h in
theorem coefficient_le :
    F.coneIdeal.toIdeal ≤ G.coneIdeal.toIdeal.comap (map e) := by
  change Ideal.span {F.form} ≤ (Ideal.span {G.form}).comap _
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,h]
  exact Ideal.subset_span (Set.mem_singleton _)

def coefficient : quotientGrading F.coneIdeal →+*ᵍ quotientGrading G.coneIdeal where
  toRingHom := Ideal.quotientMap G.coneIdeal.toIdeal (map e) (coefficient_le F G e h)
  map_mem hx := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact mk_mem_quotientGrading G.coneIdeal (MvPolynomial.IsHomogeneous.map hp e)

theorem coefficient_mk (p : Form (n+1) A) :
    coefficient F G e h (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (map e p) := rfl

theorem coefficient_X (i : Fin (n+1)) :
    coefficient F G e h (F.coordinate i) = G.coordinate i := by
  rw [Equation.coordinate,coefficient_mk,map_X]

theorem coefficient_irrelevant :
    HomogeneousIdeal.irrelevant (quotientGrading G.coneIdeal) ≤
      (HomogeneousIdeal.irrelevant (quotientGrading F.coneIdeal)).map (coefficient F G e h) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro d hd x hx
  obtain ⟨p,hp,rfl⟩ := hx
  let I := (HomogeneousIdeal.irrelevant (quotientGrading F.coneIdeal)).map (coefficient F G e h)
  have hi : Ideal.span (Set.range X) ≤ I.toIdeal.comap (Ideal.Quotient.mk G.coneIdeal.toIdeal) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro i
    change G.coordinate i ∈ I.toIdeal
    rw [← coefficient_X F G e h]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (F.coordinate_degree i))
  exact hi (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hp)

def transport : G.hypersurface ⟶ F.hypersurface :=
  Proj.map (coefficient F G e h) (coefficient_irrelevant F G e h)

theorem transport_preimage (i : Fin (n+1)) :
    transport F G e h ⁻¹ᵁ F.standardOpen i = G.standardOpen i := by
  rw [transport,Equation.standardOpen,Proj.map_preimage_basicOpen,coefficient_X]

abbrev onChart (i : Fin (n+1)) := F.chartMap G e (dvd_of_eq h) i

theorem chartι_transport (i : Fin (n+1)) :
    chartι G i ≫ transport F G e h =
      Spec.map (ofHom (onChart F G e h i)) ≫ chartι F i := by
  let θ : F.AwayRing i →+* G.AwayRing i := (G.chart_equiv i).symm.toRingHom.comp
    ((onChart F G e h i).comp (F.chart_equiv i).toRingHom)
  have hθ : ∀ a, θ (dehom _ (F.coordinate_degree i) a) =
      dehom _ (G.coordinate_degree i) (coefficient F G e h a) := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply (G.chart_equiv i).injective
    rw [coefficient_mk,G.chart_equiv_dehom]
    simp only [θ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply,F.chart_equiv_dehom]
    rfl
  have hc := Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projMap _ _
    (coefficient F G e h) (coefficient_irrelevant F G e h) Nat.one_pos
    (F.coordinate_degree i) (G.coordinate_degree i) (coefficient_X F G e h i) θ
    (fun k a ha ha' => by
      rw [← dehom_of_mem _ (F.coordinate_degree i) (n := k) (a := a) (by simpa using ha),
        hθ,dehom_of_mem _ _ (n := k) (by simpa using ha')])
  rw [chartι,transport,Category.assoc,hc,chartι,← Category.assoc,← Category.assoc,
    ← Spec.map_comp,← Spec.map_comp]
  apply congrArg (· ≫ _)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a => (G.chart_equiv i).apply_symm_apply _

theorem chartPullback (i : Fin (n+1)) :
    IsPullback (chartι G i) (Spec.map (ofHom (onChart F G e h i)))
      (transport F G e h) (chartι F i) :=
  (IsOpenImmersion.isPullback _ _ _ _ (chartι_transport F G e h i)
    (by rw [chartι_range,chartι_range,transport_preimage])).flip

theorem chartPushout (i : Fin (n+1)) :
    IsPushout (ofHom e) (ofHom (algebraMap A (F.Chart i))) (ofHom (algebraMap B (G.Chart i)))
      (ofHom (onChart F G e h i)) := by
  have hg : G = F.base e := Equation.ext h
  subst G
  let := e.toAlgebra
  refine (CommRingCat.isPushout_tensorProduct A B (F.Chart i)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (F.chartBase (B := B) i).toCommRingCatIso
    (by simp; rfl) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    exact RingHom.ext fun b => (F.chartBase (B := B) i).commutes b
  · apply CommRingCat.hom_ext
    exact RingHom.ext fun p => F.chartBase_apply (B := B) i p

theorem transportPullback :
    IsPullback (transport F G e h) (projection G) (projection F) (Spec.map (ofHom e)) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (cover F).openCover fun i => ?_
  change IsPullback (Limits.pullback.snd _ (chartι F i))
    (Limits.pullback.fst _ (chartι F i) ≫ projection G) (chartι F i ≫ projection F) _
  have hc := chartPullback F G e h i
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ (chartPushout F G e h i)).flip.of_iso
    hc.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom,Category.comp_id,hc.isoPullback_hom_snd]
  · simp only [Iso.refl_hom,Category.comp_id]
    rw [← Category.assoc,hc.isoPullback_hom_fst,chartι_projection]
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp,chartι_projection]
  · simp

@[reassoc]
theorem transport_projection : transport F G e h ≫ projection F =
    projection G ≫ Spec.map (ofHom e) := (transportPullback F G e h).w

theorem transport_id (e : A →+* A) (he : e = RingHom.id A) (h : F.form = map e F.form) :
    transport F F e h = 𝟙 _ := by
  subst e
  refine (Proj.map_congr ?_ _ _).trans Proj.map_id
  apply GradedRingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [coefficient_mk,map_id]
  rfl

theorem transport_comp (H : Equation (n+1) D) (f : B →+* D) (hf : H.form = map f G.form)
    (g : A →+* D) (hg : H.form = map g F.form) (he : f.comp e = g) :
    transport G H f hf ≫ transport F G e h = transport F H g hg := by
  rw [transport,transport,← Proj.map_comp]
  apply Proj.map_congr
  apply GradedRingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply,coefficient_mk,coefficient_mk,coefficient_mk,map_map,he]

end NcCubic.Paper.SchemeAut
