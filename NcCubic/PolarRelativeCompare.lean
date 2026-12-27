/- Compare the pointwise action presentation to the Stacks action
groupoid. The latter regards the action over the identity base morphism
as a groupoid over the base, transporting the composition domain. -/
module
public import NcCubic.PolarRelativePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory Stacks.Groupoids

private theorem ext_presentation (X Y : GroupoidScheme Base) (h₀ : X.objects = Y.objects)
    (h₁ : X.arrows = Y.arrows) (hs : HEq X.source Y.source) (ht : HEq X.target Y.target)
    (hc : HEq X.comp Y.comp) (hi : HEq X.identity Y.identity) (hv : HEq X.inverse Y.inverse) :
    X = Y := by
  cases X
  cases Y
  cases h₀
  cases h₁
  cases hs
  cases ht
  cases hc
  cases hi
  cases hv
  rfl

variable (G U : Over Base) [GrpObj G] [ModObj G U]

private def compositionAt (t : G ⊗ U ⟶ U) : pullback (snd G U) t ⟶ G ⊗ U :=
  lift ((pullback.fst _ _ ≫ fst G U) * (pullback.snd _ _ ≫ fst G U))
    (pullback.snd _ _ ≫ snd G U)

omit [ModObj G U] in
private theorem compositionAt_heq {u v : G ⊗ U ⟶ U} (e : u = v) :
    HEq (compositionAt G U u) (compositionAt G U v) := by
  cases e
  rfl

private theorem compare (a : PointAction G U) (ha : a.target = γ[G,U])
    (F : Over Base ⥤ Over Base) (hF : F = 𝟭 _) (X : GroupoidScheme Base)
    (D : pullback (F.map (snd G U)) (F.map γ[G,U]) ≅ F.obj (pullback (snd G U) γ[G,U]))
    (hd : D.hom ≫ F.map (pullback.fst (snd G U) γ[G,U]) = pullback.fst _ _)
    (hd' : D.hom ≫ F.map (pullback.snd (snd G U) γ[G,U]) = pullback.snd _ _)
    (h₀ : X.objects = F.obj U) (h₁ : X.arrows = F.obj (G ⊗ U))
    (hs : HEq X.source (F.map (snd G U))) (ht : HEq X.target (F.map γ[G,U]))
    (hc : HEq X.comp (D.hom ≫ F.map (ActionGroupoid.composition G U)))
    (hi : HEq X.identity (F.map (ActionGroupoid.identity G U)))
    (hv : HEq X.inverse (F.map (ActionGroupoid.inverse G U))) :
    X = a.groupoid := by
  subst F
  have e : D.hom = 𝟙 (pullback (snd G U) γ[G,U]) := by
    apply pullback.hom_ext
    · erw [Category.id_comp]
      exact hd
    · erw [Category.id_comp]
      exact hd'
  erw [e,Category.id_comp] at hc
  refine ext_presentation X _ h₀ h₁ hs (ht.trans (heq_of_eq ha.symm)) ?_ hi ?_
  · exact hc.trans (compositionAt_heq G U ha.symm)
  · exact hv.trans (heq_of_eq (congrArg (lift (fst G U)⁻¹) ha.symm))

theorem groupoid_comparison (a : PointAction G U) (ha : a.target = γ[G,U]) :
    (groupoidSchemeOfAction pt G U).groupoid = a.groupoid := by
  let d := groupoidSchemeOfAction pt G U
  exact compare G U a ha (Over.map (𝟙 Base)) (Over.mapId_eq _) d.groupoid
    d.compositionDomainIso d.compositionDomainIso_fst d.compositionDomainIso_snd
    d.objects_eq d.arrows_eq d.source_eq d.target_eq d.comp_eq d.identity_eq d.inverse_eq

end NcCubic.Paper.RelativeFibre
