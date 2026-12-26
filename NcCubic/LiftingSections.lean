/- Restrictions, constants and affine lifts on a closed subscheme. -/
module
public import NcCubic.Geometry.AffineSmoothness
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Opposite
open Geometry.AffineSmoothness

abbrev pt := Spec (CommRingCat.of ℂ)

variable {X Y : Scheme} {U V W : X.Opens}

def res (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

def atOpen (U : X.Opens) : Γ(X,⊤) →+* Γ(X,U) := res le_top

theorem res_res (h : W ≤ V) (k : V ≤ U) (a : Γ(X,U)) :
    res h (res k a) = res (h.trans k) a := by
  change X.presheaf.map _ (X.presheaf.map _ _) = _
  rw [← ConcreteCategory.comp_apply,← X.presheaf.map_comp]
  rfl

@[simp] theorem res_atOpen (h : V ≤ U) (a : Γ(X,⊤)) :
    res h (atOpen U a) = atOpen V a := res_res _ _ _

@[simp] theorem res_id (a : Γ(X,U)) : res le_rfl a = a := by
  change X.presheaf.map (𝟙 (op U)) a = a
  rw [X.presheaf.map_id]
  rfl

theorem section_ext {ι : Type*} (W : ι → X.Opens) (h : iSup W = ⊤)
    {s t : Γ(X,⊤)} (he : ∀ i, atOpen (W i) s = atOpen (W i) t) : s = t :=
  X.sheaf.eq_of_locally_eq' W ⊤ (fun _ => homOfLE le_top) h.ge s t he

theorem glue {ι : Type*} (W : ι → X.Opens) (h : iSup W = ⊤)
    (s : ∀ i, Γ(X,W i)) (he : ∀ i j,
      res (show W i ⊓ W j ≤ W i from inf_le_left) (s i) = res inf_le_right (s j)) :
    ∃! t : Γ(X,⊤), ∀ i, atOpen (W i) t = s i :=
  X.sheaf.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) h.ge s he

theorem res_pull (f : Y ⟶ X) (h : V ≤ U) (a : Γ(X,U)) :
    res (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from f.preimage_mono h) (f.app U a) =
      f.app V (res h a) := by
  exact (congrArg (fun g => g.hom a) (f.naturality (homOfLE h).op)).symm

theorem atOpen_pull (f : Y ⟶ X) (U : X.Opens) (a : Γ(X,⊤)) :
    atOpen (f ⁻¹ᵁ U) (f.appTop a) = f.app U (atOpen U a) := res_pull f le_top a

theorem res_const (f : X ⟶ pt) (h : V ≤ U) (c : ℂ) :
    res h (coefficientMap f U c) = coefficientMap f V c :=
  res_res h le_top _

def scalar (f : X ⟶ pt) : ℂ →+* Γ(X,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop).hom

theorem atOpen_scalar (f : X ⟶ pt) (U : X.Opens) (c : ℂ) :
    atOpen U (scalar f c) = coefficientMap f U c := rfl

theorem pull_const (f : X ⟶ pt) (i : Y ⟶ X) (U : X.Opens) (c : ℂ) :
    i.app U (coefficientMap f U c) = coefficientMap (i ≫ f) (i ⁻¹ᵁ U) c :=
  (atOpen_pull i U (scalar f c)).symm

theorem constant_functions (f : X ⟶ pt) [IsIntegral X] [UniversallyClosed f] :
    Function.Bijective (scalar f) := by
  have hint : (scalar f).IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  algebraize [scalar f]
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end NcCubic.Paper.Lifting
