/- Through every point of the test scheme there is an affine fppf
neighbourhood over which the given stack object admits a frame. -/
module
public import NcCubic.PaperRelativeLocalModel
public import NcCubic.PaperRelativeLocalOpen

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

abbrev framed {Z : BigFppfOver C Base h.base} (x : (A).obj Z ⟶ U) : b.small.p.Fiber Z :=
  term D h b (T := (A).obj Z) Z.left.property x

theorem frame_at (y : b.small.p.Fiber T) (t : (P).obj T) :
    ∃ (Z : BigFppfOver C Base h.base) (f : Z ⟶ T), IsAffine ((P).obj Z) ∧ Flat ((P).map f) ∧
      LocallyOfFinitePresentation ((P).map f) ∧ t ∈ Set.range ((P).map f) ∧
      ∃ x : (A).obj Z ⟶ U, Nonempty (framed D h b x ≅ pullbackFiber b.small.p y f) := by
  obtain ⟨R,hR,H⟩ := local_model h.realization b y
  obtain ⟨W,f,hf,hflat,hfp,w,hw⟩ := BigFppfOver.exists_mem_of_mem_topology C Base h.base hR t
  obtain ⟨v,⟨i⟩⟩ := H hf
  obtain ⟨Z,j,hZ,hj,⟨z,hz⟩,x,hx⟩ := affine_frame D h v w
  refine ⟨Z,j ≫ f,hZ,?_,?_,⟨z,?_⟩,x,⟨?_⟩⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp,Scheme.Hom.comp_apply,hz]
    exact hw
  · have he := congrArg (obj D.action h b (T := Z)) hx
    exact eqToIso he ≪≫ refineModel h.realization b y f v i j

end NcCubic.Paper.RelativeArrows.Families
