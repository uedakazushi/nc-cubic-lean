/- Points of a large fibred category tested by presheaf charts.
The morphism universe of the target may be larger than the site's,
as happens for the fppf stackification. -/
module
public import NcCubic.StackQuotientActual
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackProjection

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Tests
open AlgebraicGeometry AlgebraicGeometry.Stack CategoryTheory Opposite
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
universe v t v' t'
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
  {X : BasedCategory.{v,t} (BigFppfOver B S hS)}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
  (hX : X.p.IsFiberedInGroupoids) (a : (fibredCategory B S hS F).val ⥤ᵇ X)

def sectionAt {U : BigFppfOver B S hS} (s : F.obj (op U)) : X.p.Fiber U :=
  ⟨a.obj ⟨U,Discrete.mk s⟩,a.w_obj _⟩

def image (p : Space.FieldValuedPoint B S hS F) : Stack.FieldValuedPoint B S hS X where
  carrier := p.carrier
  field := p.field
  base := p.siteObject
  isSpec := Iso.refl _
  obj := (sectionAt a p.value).1
  «over» := (sectionAt a p.value).2

theorem transport {U V : BigFppfOver B S hS} {s : F.obj (op U)} {r : F.obj (op V)}
    (f : V ⟶ U) (e : r = F.map f.op s) :
    ∃ φ : (sectionAt a r).1 ⟶ (sectionAt a s).1, X.p.IsHomLift f φ := by
  let ψ : (⟨V, Discrete.mk r⟩ : (fibredCategory B S hS F).val.obj) ⟶ ⟨U, Discrete.mk s⟩ :=
    ⟨f,eqToHom (congrArg Discrete.mk e)⟩
  have : (fibredCategory B S hS F).val.p.IsHomLift f ψ :=
    IsHomLift.of_fac' _ f ψ rfl rfl (by rfl)
  exact ⟨a.map ψ, BasedFunctor.preserves_isHomLift a f ψ⟩

theorem over_section {U : BigFppfOver B S hS} (s : F.obj (op U))
    (p : Space.FieldValuedPoint B S hS (yoneda.obj U)) :
    ∃ φ : (image a (Space.FieldValuedPoint.map B S hS _ (yonedaEquiv.symm s) p)).obj ⟶
      (sectionAt a s).1, X.p.IsHomLift p.value φ :=
  transport a p.value (by simp [Space.FieldValuedPoint.map]; rfl)

theorem same_image {p q : Space.FieldValuedPoint B S hS F}
    (e : Space.FieldValuedPoint.HasCommonExtension B S hS F p q) :
    Stack.FieldValuedPoint.HasCommonExtension (image a p) (image a q) := by
  obtain ⟨r,⟨f,hf⟩,⟨g,hg⟩⟩ := e
  obtain ⟨i,-⟩ := transport a f hf.symm
  obtain ⟨j,-⟩ := transport a g hg.symm
  exact ⟨image a r,⟨i⟩,⟨j⟩⟩

def onPoints : Space.points B S hS F → Stack.points B S hS X hX :=
  Quot.lift (fun p => pointClass B S hS X hX (image a p)) fun _ _ e =>
    (class_eq_class_iff_hasCommonExtension B S hS X hX _ _).mpr (same_image a e)

theorem onPoints_apply (p : Space.FieldValuedPoint B S hS F) :
    onPoints hX a (p.class B S hS F) = pointClass B S hS X hX (image a p) := rfl

end NcCubic.Paper.StackQuotient.Tests
