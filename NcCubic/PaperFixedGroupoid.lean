/- The scheme groupoid of a finite group acting by automorphisms.
Its source is finite étale, and its arrows on topological points give
exactly the abstract orbit relation. -/
module
public import NcCubic.PaperFixedCopies
public import NcCubic.PaperFixedOrbit
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ActionGroupoid

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeOrbit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G : Type} [Group G] (U : Over Base) (a : G →* Aut U)

def underlying : G →* (U.left ≃ₜ U.left) where
  toFun g := (a g).asIso.hom.left.homeomorph
  map_one' := by
    ext x
    change (a 1).asIso.hom.left x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change (a (g*h)).asIso.hom.left x = (a g).asIso.hom.left ((a h).asIso.hom.left x)
    rw [map_mul,Aut.mul_asIso,Iso.trans_hom,Over.comp_left,Scheme.Hom.comp_apply]

def relation : Stacks.Groupoids.GroupoidScheme Base :=
  let := constantGroupSchemeModObj U a
  (groupoidSchemeOfAction (Over.mk (𝟙 Base)) (Constant G) U).groupoid

theorem objects_eq : (relation U a).objects.left = U.left := rfl

theorem source_eq : (relation U a).source.left = pullback.snd (Constant G).hom U.hom := rfl

theorem target_eq :
    let := constantGroupSchemeModObj U a
    (relation U a).target.left = (γ[Constant G,U]).left := rfl

theorem leg_source (g : G) (x : U.left) :
    (relation U a).source.left ((constantGroupSchemeLeg U g).left x) = x := by
  change (snd (Constant G) U).left ((constantGroupSchemeLeg U g).left x) = _
  rw [← Scheme.Hom.comp_apply,← Over.comp_left,constantGroupSchemeLeg_snd]
  rfl

theorem leg_target (g : G) (x : U.left) :
    (relation U a).target.left ((constantGroupSchemeLeg U g).left x) =
      underlying U a g x := by
  let := constantGroupSchemeModObj U a
  change (γ[constantGroupSchemeObj G Base,U]).left ((constantGroupSchemeLeg U g).left x) =
    (a g).asIso.hom.left x
  rw [← Scheme.Hom.comp_apply,← Over.comp_left,constantGroupSchemeLeg_smul]

theorem arrows (x y : U.left) :
    (∃ z : (relation U a).arrows.left, (relation U a).source.left z = x ∧
      (relation U a).target.left z = y) ↔ ∃ g, underlying U a g x = y := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    obtain ⟨g,w,hw⟩ := copies_cover (constantGroupSchemeLeg U)
      (isColimit_constantGroupSchemeTensorCofan (G := G) U) z
    refine ⟨g,?_⟩
    erw [← hw,leg_source,leg_target]
  · rintro ⟨g,rfl⟩
    exact ⟨(constantGroupSchemeLeg U g).left x,leg_source U a g x,leg_target U a g x⟩

theorem source_surjective : Surjective (relation U a).source.left :=
  ⟨fun x => ⟨_,leg_source U a (1 : G) x⟩⟩

theorem source_etale [Finite G] : Etale (relation U a).source.left := by
  have := etale G
  change Etale (pullback.snd (Constant G).hom U.hom)
  infer_instance

theorem source_finite [Finite G] : IsFinite (relation U a).source.left := by
  have := finite G
  change IsFinite (pullback.snd (Constant G).hom U.hom)
  infer_instance

end NcCubic.Paper.SchemeOrbit
