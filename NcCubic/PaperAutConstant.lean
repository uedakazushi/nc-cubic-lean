/- Constant cubic families and their fibres over complex points. -/
module
public import NcCubic.PaperAutAction
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Constant
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open ProjectiveAut (group)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ) {A B C : Type}
  [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

abbrev source (A : Type) [CommRing A] [Algebra ℂ A] := F.base (algebraMap ℂ A)

abbrev toComplex (A : Type) [CommRing A] [Algebra ℂ A] := Spec.map (ofHom (algebraMap ℂ A))

abbrev proj (A : Type) [CommRing A] [Algebra ℂ A] := transport F (source F A) (algebraMap ℂ A) rfl

abbrev aut (A : Type) [CommRing A] [Algebra ℂ A] := Aut (over (source F A))

theorem square (A : Type) [CommRing A] [Algebra ℂ A] :
    IsPullback (proj F A) (projection (source F A)) (projection F) (toComplex A) :=
  transportPullback _ _ _ rfl

theorem form_map (e : A →ₐ[ℂ] B) : (source F B).form = map e.toRingHom (source F A).form := by
  change map (algebraMap ℂ B) F.form = map e.toRingHom (map (algebraMap ℂ A) F.form)
  rw [map_map,show e.toRingHom.comp (algebraMap ℂ A) = algebraMap ℂ B from e.comp_algebraMap]

theorem form_specialize (e : A →ₐ[ℂ] ℂ) : F.form = map e.toRingHom (source F A).form := by
  rw [← form_map]
  change F.form = map (algebraMap ℂ ℂ) F.form
  rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,map_id]

abbrev transition (e : A →ₐ[ℂ] B) := transport (source F A) (source F B) e.toRingHom (form_map F e)
abbrev extend (e : A →ₐ[ℂ] B) := change (source F A) (source F B) e.toRingHom (form_map F e)
abbrev fibre (e : A →ₐ[ℂ] ℂ) := transport (source F A) F e.toRingHom (form_specialize F e)
abbrev specialize (e : A →ₐ[ℂ] ℂ) := change (source F A) F e.toRingHom (form_specialize F e)

@[reassoc]
theorem transition_proj (e : A →ₐ[ℂ] B) : transition F e ≫ proj F A = proj F B :=
  transport_comp _ _ _ _ _ _ _ _ _ e.comp_algebraMap

theorem transition_comp (e : A →ₐ[ℂ] B) (f : B →ₐ[ℂ] C) :
    transition F f ≫ transition F e = transition F (f.comp e) :=
  transport_comp _ _ _ _ _ _ _ _ _ rfl

theorem extend_comp (e : A →ₐ[ℂ] B) (f : B →ₐ[ℂ] C) (φ : aut F A) :
    extend F f (extend F e φ) = extend F (f.comp e) φ :=
  change_comp _ _ _ _ _ _ _ _ _ rfl _

theorem specialize_comp (e : A →ₐ[ℂ] B) (f : B →ₐ[ℂ] ℂ) (φ : aut F A) :
    specialize F f (extend F e φ) = specialize F (f.comp e) φ :=
  change_comp _ _ _ _ _ _ _ _ _ rfl _

theorem fibre_proj (e : A →ₐ[ℂ] ℂ) : fibre F e ≫ proj F A = 𝟙 _ := by
  have h : F.form = map (RingHom.id ℂ) F.form := by rw [map_id]
  exact (transport_comp F _ _ rfl _ _ (form_specialize F e) _ h e.comp_algebraMap).trans
    (transport_id F _ rfl h)

theorem smooth (A : Type) [CommRing A] [Algebra ℂ A] (hN : 2 ≤ n+1) :
    Smooth (projection (source F A)) :=
  MorphismProperty.of_isPullback (square F A) (LinearAction.smooth F hN)

theorem reduced (A : Type) [CommRing A] [Algebra ℂ A] [_root_.IsReduced A] [IsNoetherianRing A]
    (hN : 2 ≤ n+1) : IsReduced (source F A).hypersurface := by
  have hs := smooth F A hN
  have : GeometricallyReduced (projection (source F A)) := by
    constructor
    intro K _ y Z fst snd h
    have : Smooth snd := MorphismProperty.of_isPullback h hs
    have : IsNormal Z := isNormal_of_isRegular _ (isRegular_of_smooth_over_field snd)
    infer_instance
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
    (projection (source F A))

theorem structure_finiteType (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    LocallyOfFiniteType (toComplex A) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem spec_algHom (p : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of A))
    (hp : p ≫ toComplex A = 𝟙 _) :
    ∃ e : A →ₐ[ℂ] ℂ, Spec.map (ofHom e.toRingHom) = p := by
  let q := Spec.preimage p
  have he : ofHom (algebraMap ℂ A) ≫ q = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_id,Spec.map_preimage]
    exact hp
  exact ⟨⟨q.hom,fun a => DFunLike.congr_fun (congrArg (fun u => u.hom) he) a⟩,Spec.map_preimage _⟩

theorem point_fibre (p : Spec (CommRingCat.of ℂ) ⟶ (source F A).hypersurface)
    (hp : p ≫ projection (source F A) ≫ toComplex A = 𝟙 _) :
    ∃ e : A →ₐ[ℂ] ℂ, p ≫ proj F A ≫ fibre F e = p := by
  obtain ⟨e,he⟩ := spec_algHom (p ≫ projection (source F A)) ((Category.assoc _ _ _).trans hp)
  refine ⟨e,(square F A).hom_ext ?_ ?_⟩
  · rw [Category.assoc,Category.assoc,fibre_proj,Category.comp_id]
  · rw [Category.assoc,Category.assoc,transport_projection,← Category.assoc (proj F A),
      (square F A).w,← Category.assoc _ _ (Spec.map (ofHom e.toRingHom)),hp,Category.id_comp,he]

end NcCubic.Paper.SchemeAut.Constant
