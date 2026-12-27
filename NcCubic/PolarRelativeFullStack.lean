/- The stabilizer gerbe is a full substack of the moduli of
cubics. Full faithfulness is verified over every test scheme. -/
module
public import NcCubic.PolarRelativeFullSections
public import NcCubic.PolarRelativeProduct
public import NcCubic.PolarRelativeGerbe

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory

variable {C : BigFppfSite.{0}} {X Y : GroupoidScheme Base} {f : X.Hom Y}

theorem unique_arrows (h : FullyFaithful f) {T : Over Base} (x y : T ⟶ X.objects)
    (r : T ⟶ Y.arrows) (hs : r ≫ Y.source = x ≫ f.mapObjects)
    (ht : r ≫ Y.target = y ≫ f.mapObjects) :
    ∃! a : T ⟶ X.arrows, a ≫ f.mapArrows = r ∧ a ≫ X.source = x ∧ a ≫ X.target = y := by
  unfold FullyFaithful at h
  obtain ⟨a,ha,hb⟩ := h.exists_lift r (lift x y) (by
    rw [endpoints,both,comp_lift,comp_lift,hs,ht,lift_fst_assoc,lift_snd_assoc])
  refine ⟨a,⟨ha,?_,?_⟩,?_⟩
  · have he := congrArg (· ≫ fst X.objects X.objects) hb
    rwa [Category.assoc,endpoints,lift_fst,lift_fst] at he
  · have he := congrArg (· ≫ snd X.objects X.objects) hb
    rwa [Category.assoc,endpoints,lift_snd,lift_snd] at he
  · rintro b ⟨h₁,h₂,h₃⟩
    apply h.hom_ext (h₁.trans ha.symm)
    rw [hb,endpoints,comp_lift,h₂,h₃]

theorem unique_sections (hX : Suitable C X) (hY : Suitable C Y) (h : FullyFaithful f) :
    Descent.FullSections (realize hX hY f) := by
  intro T x y r hs ht
  let A := Space.siteToOver C hX.base
  change T.unop ⟶ hX.objectSite at x y
  change T.unop ⟶ hY.arrowSite at r
  obtain ⟨a,⟨ha,hb,hc⟩,hu⟩ := unique_arrows h (A.map x) (A.map y) (A.map r)
    (congrArg A.map hs) (congrArg A.map ht)
  obtain ⟨b,rfl⟩ := A.map_surjective (X := T.unop) (Y := hX.arrowSite) a
  refine ⟨b,⟨A.map_injective ha,A.map_injective hb,A.map_injective hc⟩,?_⟩
  rintro c ⟨h₁,h₂,h₃⟩
  apply A.map_injective
  exact hu (A.map c) ⟨congrArg A.map h₁,congrArg A.map h₂,congrArg A.map h₃⟩

theorem full_stack_map (hX : Suitable C X) (hY : Suitable C Y) (h : FullyFaithful f) :
    (stackMap hX hY f).toFunctor.Full ∧ (stackMap hX hY f).toFunctor.Faithful :=
  Descent.fully_faithful (unique_sections hX hY h)

end NcCubic.Paper.RelativeFibre
