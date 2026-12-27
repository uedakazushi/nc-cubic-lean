/- The inverse image of the image of a component is the union
of its translates. Work directly on the points of the fppf stack. -/
module
public import NcCubic.PaperFixedPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open AlgebraicGeometry CategoryTheory Family StackQuotient
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ)
  {C : BigFppfSite.{0}} (H : Suitable C (presentation F (Nat.succ_pos n)))

theorem stack_saturation (D : Set (Poisson F).left) :
    H.atlas ⁻¹' (H.atlas '' D) =
      ⋃ g : group F, underlying F (Nat.succ_pos n) g '' D := by
  have h := chart_eq F _ H.atlas (stackChart F H)
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨g,rfl⟩ := (h x y).mp he
    exact Set.mem_iUnion.mpr ⟨g,x,hx,rfl⟩
  · intro hy
    obtain ⟨g,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨x,hx,(h _ _).mpr ⟨g,rfl⟩⟩

theorem stack_closed : IsClosedMap H.atlas := by
  have := finite_group F (Nat.succ_pos n)
  intro D hD
  rw [← (stackChart F H).quotient.isCoinducing.isClosed_preimage,stack_saturation F H]
  exact isClosed_iUnion_of_finite fun g =>
    (underlying F (Nat.succ_pos n) g).isClosedMap _ hD

theorem stack_image_iff (Z W : irreducibleComponents (Poisson F).left) :
    H.atlas '' Z.val = H.atlas '' W.val ↔
      ∃ g, underlying F (Nat.succ_pos n) g '' Z.val = W.val := by
  rw [← stackComponents_image F H Z,← stackComponents_image F H W,
    Subtype.val_injective.eq_iff,(stackComponents F H).injective.eq_iff]
  exact Quotient.eq

end NcCubic.Paper.ProjectiveAut
