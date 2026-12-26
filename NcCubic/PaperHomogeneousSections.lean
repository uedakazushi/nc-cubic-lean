/- A closed immersion into projective space lets us compute the actual
global vector fields via the direct image. We retain the complex scalar
action induced by the structure morphism throughout. -/
module
public import NcCubic.PaperHomogeneousGeometry
public import StacksFrontier.AlgebraicGeometry.ModuleGlobalSections
public import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open AlgebraicGeometry CategoryTheory Geometry VectorFields
attribute [local instance] fieldScalars
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

abbrev global (F : X.Modules) :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom).obj
    ((moduleGlobalSections X).obj F)

theorem scalar (c : ℂ) :
    AffineSmoothness.coefficientMap f ⊤ c =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom c := by
  have h : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
  rw [AffineSmoothness.coefficientMap,h]
  rfl

def globalEquiv (p : Y ⟶ Spec (CommRingCat.of ℂ)) (i : X ⟶ Y) (hi : i ≫ p = f) :
    Fields f ≃ₗ[ℂ] global p ((Scheme.Modules.pushforward i).obj (tangentSheaf f)) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    change AffineSmoothness.coefficientMap f ⊤ c • x =
      (i.appTop.hom (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom c)) • x
    rw [scalar]
    have h : f.appTop = p.appTop ≫ i.appTop :=
      (congrArg (fun z => z.appTop) hi.symm).trans (Scheme.Hom.comp_appTop i p)
    rw [h]
    rfl

theorem finite_of_closed [LocallyOfFiniteType f] (p : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsLocallyNoetherian Y] (i : X ⟶ Y) [IsClosedImmersion i] (hi : i ≫ p = f)
    (h : ∀ F : Y.Modules, F.IsCoherent → Module.Finite ℂ (global p F)) :
    FiniteDimensional ℂ (Fields f) := by
  have : (tangentSheaf f).IsCoherent := coherent f
  have hF := Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite
    i (tangentSheaf f)
  have := h _ hF
  exact Module.Finite.equiv (globalEquiv f p i hi).symm

end NcCubic.Paper.Homogeneous
