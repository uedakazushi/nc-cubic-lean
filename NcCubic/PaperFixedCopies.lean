/- The canonical group scheme of a finite group is finite étale. We also
record how its action correspondence decomposes on scheme points. -/
module
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantAction
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Etale.Pi

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeOrbit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonoidalCategory
variable {G : Type} {S : Scheme.{0}} {X Y : Over S} (l : G → (X ⟶ Y))
  (hc : IsColimit (Cofan.mk Y l))

def copies (hc : IsColimit (Cofan.mk Y l)) : (∐ fun _ : G => X.left) ≅ Y.left :=
  (coproductIsCoproduct (fun _ : G => X.left)).coconePointUniqueUpToIso
    ((Cofan.isColimitMapCoconeEquiv (Over.forget S) _ _)
      (isColimitOfPreserves (Over.forget S) hc))

theorem copies_ι (hc : IsColimit (Cofan.mk Y l)) (i : G) :
    Sigma.ι _ i ≫ (copies l hc).hom = (l i).left :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct (fun _ : G => X.left))
    ((Cofan.isColimitMapCoconeEquiv (Over.forget S) _ _)
      (isColimitOfPreserves (Over.forget S) hc)) ⟨i⟩

theorem copies_cover (hc : IsColimit (Cofan.mk Y l)) (y : Y.left) :
    ∃ (i : G) (x : X.left), (l i).left x = y := by
  obtain ⟨i,x,h⟩ := (sigmaOpenCover (fun _ : G => X.left)).exists_eq ((copies l hc).inv y)
  refine ⟨i,x,?_⟩
  erw [← copies_ι l hc i,Scheme.Hom.comp_apply]
  change (Sigma.ι (fun _ : G => X.left) i) x = (copies l hc).inv y at h
  rw [h,← Scheme.Hom.comp_apply,Iso.inv_hom_id]
  rfl

variable (G)

abbrev Base : Scheme := Spec (CommRingCat.of ℂ)
abbrev Constant : Over Base := constantGroupSchemeObj G Base

def copiesOfBase : (∐ fun _ : G => Base) ≅ (Constant G).left :=
  copies (constantGroupSchemePoint G Base) (isColimit_constantGroupSchemeCofan G Base)

abbrev scalars : CommRingCat.of ℂ ⟶ CommRingCat.of (G → ℂ) :=
  CommRingCat.ofHom (algebraMap ℂ (G → ℂ))

theorem copies_structure :
    (copiesOfBase G).hom ≫ (Constant G).hom =
      sigmaSpec (fun _ : G => CommRingCat.of ℂ) ≫ Spec.map (scalars G) := by
  apply Sigma.hom_ext
  intro i
  erw [copiesOfBase,← Category.assoc,copies_ι,← Category.assoc,ι_sigmaSpec,
    ← Spec.map_comp]
  exact (Over.w (constantGroupSchemePoint G Base i)).trans (Spec.map_id _).symm

variable [Finite G]

theorem finite : IsFinite (Constant G).hom := by
  have := (inferInstance : MorphismProperty.IsStableUnderBaseChange (@IsFinite.{0})).respectsIso
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsFinite.{0}) (copiesOfBase G).hom,
    copies_structure]
  have h : IsFinite (Spec.map (scalars G)) := IsFinite.SpecMap_iff _ |>.mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  infer_instance

theorem etale : Etale (Constant G).hom := by
  have := (inferInstance : MorphismProperty.IsStableUnderBaseChange (@Etale.{0})).respectsIso
  rw [← MorphismProperty.cancel_left_of_respectsIso (@Etale.{0}) (copiesOfBase G).hom,
    copies_structure]
  have h : Etale (Spec.map (scalars G)) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  infer_instance

end NcCubic.Paper.SchemeOrbit
