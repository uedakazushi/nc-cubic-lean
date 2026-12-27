/- Two forms of local essential surjectivity. A cartesian arrow into a
given object along a covering morphism is equivalent to an isomorphism
in the corresponding fibre with its chosen pullback. -/
module
public import StacksFrontier.CategoryTheory.Sites.Stackification.TwoFibreProductGroupoid
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.Functoriality

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {X Y : BasedCategory.{1,1} C}
    (J : GrothendieckTopology C) (i : X ⥤ᵇ Y)

def Covers : Prop :=
  ∀ y : Y.obj, ∃ R ∈ J (Y.p.obj y), ∀ ⦃V⦄ (u : V ⟶ Y.p.obj y), R u →
    ∃ (x : X.obj) (φ : i.obj x ⟶ y), Y.p.IsStronglyCartesian u φ

variable [Y.p.IsFibered]

def CoversFibres : Prop :=
  ∀ U (y : Y.p.Fiber U), ∃ R ∈ J U, ∀ ⦃V⦄ ⦃u : V ⟶ U⦄, R u →
    (fiberFunctorOfCompEq i.w V).essImage (pullbackFiber Y.p y u)

theorem covers_iff : Covers J i ↔ CoversFibres J i := by
  constructor
  · rintro h U ⟨y,rfl⟩
    obtain ⟨R,hR,H⟩ := h y
    refine ⟨R,hR,fun V u hu => ?_⟩
    obtain ⟨x,φ,hφ⟩ := H u hu
    have he : X.p.obj x = V :=
      (Functor.congr_obj i.w x).symm.trans (IsHomLift.domain_eq Y.p u φ)
    refine ⟨Fiber.mk he,⟨?_⟩⟩
    exact fiberIsoOfCartesian u φ (IsPreFibered.pullbackMap (p := Y.p) (a := y) rfl u)
      inferInstance inferInstance
  · intro h y
    obtain ⟨R,hR,H⟩ := h _ (Fiber.mk (show Y.p.obj y = _ from rfl))
    refine ⟨R,hR,fun V u hu => ?_⟩
    obtain ⟨x,⟨e⟩⟩ := H hu
    let p := IsPreFibered.pullbackMap (p := Y.p) (a := y) rfl u
    refine ⟨x.val,Fiber.fiberInclusion.map e.hom ≫ p,?_⟩
    have h₁ : Y.p.IsStronglyCartesian (𝟙 V) (Fiber.fiberInclusion.map e.hom) := inferInstance
    have h₂ : Y.p.IsStronglyCartesian u p := by unfold p; infer_instance
    have h₃ : Y.p.IsStronglyCartesian (𝟙 V ≫ u) (Fiber.fiberInclusion.map e.hom ≫ p) :=
      inferInstance
    rwa [Category.id_comp] at h₃

end NcCubic.Paper.RelativeFibre.Descent
