/- Local presentation and its reindexing in any small model of a
quotient stack.  The base object can be any scheme of the given site. -/
module
public import NcCubic.PolarRelativeFieldObjects

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Stack RelativeFibre.Descent
open CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS B)
    (m : Model (quotientStack G)) {T W V : BigFppfOver C S hS}

local instance : m.small.p.IsFibered := m.src.isFibered

abbrev toModel := m.src.isFibredOneMorphism m.equivBased.inverse.w

theorem local_model (y : m.small.p.Fiber T) :
    ∃ R ∈ BigFppfOver.topology C S hS T, ∀ ⦃V⦄ ⦃f : V ⟶ T⦄, R f →
      ∃ v : G.objects.obj.obj (op V),
        Nonempty (modelObject G m v ≅ pullbackFiber m.small.p y f) := by
  let z := (fiberFunctorOfCompEq m.equivBased.functor.w T).obj y
  obtain ⟨R,hR,h⟩ := (covers_iff _ _).mp (presents G).objects T z
  have := m.src.fiber_isGroupoid T
  let u : (fiberFunctorOfCompEq m.equivBased.inverse.w T).obj z ⟶ y :=
    ⟨m.equivBased.unitIso.hom.toNatTrans.app y.val,
      m.equivBased.unitIso.hom.isHomLift y.property⟩
  refine ⟨R,hR,fun V f hf => ?_⟩
  obtain ⟨w,⟨i⟩⟩ := h hf
  obtain ⟨v,hv⟩ := every_pre G w
  let F := fiberFunctorOfCompEq m.equivBased.inverse.w V
  exact ⟨v,⟨F.mapIso (eqToIso hv.symm ≪≫ i) ≪≫
    ((toModel G m).mapPullbackFiberIso z f).symm ≪≫ pullbackFiberIso (asIso u) f⟩⟩

def modelPullback (v : G.objects.obj.obj (op T)) (f : V ⟶ T) :
    pullbackFiber m.small.p (modelObject G m v) f ≅
      modelObject G m (G.objects.obj.map f.op v) :=
  let x := (pointwiseToQuotientStackFiber G T).obj v
  ((toModel G m).mapPullbackFiberIso x f) ≪≫
    (fiberFunctorOfCompEq m.equivBased.inverse.w V).mapIso
      (presentedPullbackIso G T v x rfl (Over.mk f))

def refineModel (y : m.small.p.Fiber T) (f : W ⟶ T) (v : G.objects.obj.obj (op W))
    (i : modelObject G m v ≅ pullbackFiber m.small.p y f) (j : V ⟶ W) :
    modelObject G m (G.objects.obj.map j.op v) ≅ pullbackFiber m.small.p y (j ≫ f) :=
  (modelPullback G m v j).symm ≪≫ pullbackFiberIso i j ≪≫ pullbackFiberCompIso y f j

end NcCubic.Paper.RelativeArrows.Families
