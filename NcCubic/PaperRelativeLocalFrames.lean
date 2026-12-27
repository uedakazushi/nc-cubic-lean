/- A-v66, def:pg-relative-pois-stack. Every object of either quotient
is fppf locally represented on affines by an actual framed object.
One affine source is supplied through each point of the test scheme. -/
module
public import NcCubic.PaperRelativeLocalPoint
public import StacksFrontier.AlgebraicGeometry.Descent.FlatCoproductRefinement

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Stack RelativeFibre.Descent
open CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open SchemeOrbit RelativeScheme RelativePGL Stacks.Groupoids
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {U V : Over Base}
    {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
    (D : Framing a p) (h : StackQuotient.Suitable C D.action.groupoid)

local notation "P" => BigFppfOver.toScheme C Base h.base
local notation "A" => Space.siteToOver C h.base

variable (b : Model (quotientStack h.realization)) {T W : BigFppfOver C Base h.base}

local instance : b.small.p.IsFibered := b.src.isFibered

theorem affine_frames (y : b.small.p.Fiber T) :
    ∃ (Z : (P).obj T → BigFppfOver C Base h.base) (f : ∀ t, Z t ⟶ T)
      (x : ∀ t, (A).obj (Z t) ⟶ U),
      Sieve.ofArrows Z f ∈ BigFppfOver.topology C Base h.base T ∧
      ∀ t, IsAffine ((P).obj (Z t)) ∧ Flat ((P).map (f t)) ∧
        LocallyOfFinitePresentation ((P).map (f t)) ∧ t ∈ Set.range ((P).map (f t)) ∧
        Nonempty (term D h b (T := (A).obj (Z t)) (Z t).left.property (x t) ≅
          pullbackFiber b.small.p y (f t)) := by
  choose Z f ha hf hp ht x hx using frame_at D h b y
  exact ⟨Z,f,x,BigFppfOver.ofArrows_mem_topology_of_flat_lfp C Base h.base Z f
    (fun t => ⟨t,ht t⟩) hf hp,fun t => ⟨ha t,hf t,hp t,ht t,hx t⟩⟩

end NcCubic.Paper.RelativeArrows.Families
