/- Relative points on every affine complex test scheme. Evaluation on an
affine open and its canonical universal point are inverse operations. -/
module
public import NcCubic.Geometry.AffineSmoothness
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

@[ext] structure Point (f : X ⟶ Spec (CommRingCat.of ℂ)) (R : Type)
    [CommRing R] [Algebra ℂ R] where
  hom : Spec (CommRingCat.of R) ⟶ X
  over : hom ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

namespace Point

def map (p : Point f R) (e : R →ₐ[ℂ] S) : Point f S where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ p.hom
  over := by
    rw [Category.assoc,p.over,← Spec.map_comp]
    apply congrArg Spec.map
    ext c
    exact e.commutes c

@[simp] theorem map_id (p : Point f R) : p.map (AlgHom.id ℂ R) = p := by
  apply Point.ext
  change Spec.map (𝟙 (CommRingCat.of R)) ≫ p.hom = _
  simp

theorem map_map (p : Point f R) (e : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] T) :
    (p.map e).map g = p.map (g.comp e) := by
  apply Point.ext
  change _ ≫ _ ≫ p.hom = _
  rw [← Category.assoc,← Spec.map_comp]
  rfl

def In (p : Point f R) (U : X.Opens) := (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ p.hom ⁻¹ᵁ U

theorem In.map {p : Point f R} {U : X.Opens} (h : p.In U) (e : R →ₐ[ℂ] S) :
    (p.map e).In U := fun _ _ => h (TopologicalSpace.Opens.mem_top _)

theorem In.mono {p : Point f R} {U V : X.Opens} (h : p.In V) (k : V ≤ U) : p.In U :=
  fun _ hx => k (h hx)

def value (p : Point f R) (U : X.Opens) (h : p.In U) : Γ(X,U) →+* R :=
  (p.hom.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

theorem value_const (p : Point f R) (U : X.Opens) (h : p.In U) (c : ℂ) :
    p.value U h (AffineSmoothness.coefficientMap f U c) = algebraMap ℂ R c := by
  have he : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top ≫
      p.hom.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom =
      CommRingCat.ofHom (algebraMap ℂ R) := by
    rw [Scheme.Hom.appLE_comp_appLE_assoc]
    have hh : (p.hom ≫ f).appLE ⊤ ⊤ le_top = (p.hom ≫ f).appTop :=
      Scheme.Hom.appLE_eq_app _
    rw [hh,p.over,Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  exact congrArg (fun z => z.hom c) he

theorem value_res (p : Point f R) {U V : X.Opens} (h : p.In V) (k : V ≤ U)
    (a : Γ(X,U)) : p.value V h (X.presheaf.map (homOfLE k).op a) =
      p.value U (h.mono k) a := by
  have he : X.presheaf.map (homOfLE k).op ≫ p.hom.appLE V ⊤ h ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom =
      p.hom.appLE U ⊤ (h.mono k) ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
    rw [Scheme.Hom.map_appLE_assoc]
  exact congrArg (fun z => z.hom a) he

theorem value_map (p : Point f R) (e : R →ₐ[ℂ] S) (U : X.Opens) (h : p.In U)
    (a : Γ(X,U)) : (p.map e).value U (h.map e) a = e (p.value U h a) := by
  let g := CommRingCat.ofHom e.toRingHom
  have he : (Spec.map g ≫ p.hom).appLE U ⊤ (h.map e) ≫
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom =
      p.hom.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ g := by
    rw [← Scheme.ΓSpecIso_naturality]
    have hh : (Spec.map g).appTop = (Spec.map g).appLE ⊤ ⊤ le_top :=
      Scheme.Hom.app_eq_appLE _
    rw [hh,Scheme.Hom.appLE_comp_appLE_assoc]
  exact congrArg (fun z => z.hom a) he

theorem value_congr {p q : Point f R} (eq : p = q) (U : X.Opens)
    (h : p.In U) (k : q.In U) (a : Γ(X,U)) : p.value U h a = q.value U k a := by
  subst q
  rfl

def algValue (p : Point f R) (U : X.Opens) (h : p.In U) :
    letI : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
    Γ(X,U) →ₐ[ℂ] R := by
  letI : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
  exact { p.value U h with commutes' := p.value_const U h }

def universal (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.affineOpens) :
    letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
    Point f Γ(X,U.val) := by
  letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  refine ⟨U.property.fromSpec,?_⟩
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.property le_top,
    IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,← Spec.map_comp]
  rfl

theorem universal_in (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.affineOpens) :
    letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
    (universal f U).In U.val := le_of_eq U.property.fromSpec_preimage_self.symm

theorem value_universal (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.affineOpens) (a : Γ(X,U.val)) :
    letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
    (universal f U).value U.val (universal_in f U) a = a := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  have he : U.property.fromSpec.appLE U.val ⊤ (universal_in f U) ≫
      (Scheme.ΓSpecIso Γ(X,U.val)).hom = 𝟙 _ := by
    rw [Scheme.Hom.appLE,U.property.fromSpec_app_self,
      Category.assoc (Scheme.ΓSpecIso Γ(X,U.val)).inv,← Functor.map_comp]
    simp
  exact congrArg (fun z => z.hom a) he

theorem map_universal (p : Point f R) (U : X.affineOpens) (h : p.In U.val) :
    letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
    (universal f U).map (p.algValue U.val h) = p := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  apply Point.ext
  change Spec.map (p.hom.appLE U.val ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
    U.property.fromSpec = p.hom
  rw [Spec.map_comp,Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec p.hom U.property (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top,← Scheme.isoSpec_Spec_hom,Iso.hom_inv_id_assoc]

end Point
end NcCubic.Paper
