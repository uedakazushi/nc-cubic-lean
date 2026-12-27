/- A-v66, Proposition pg-fixed-stack-algebraic. The quotient is
formed by fppf stackification of the geometric action. The map from
orbits of components is specified by the image under the atlas. -/
module
public import NcCubic.StackQuotientFiniteModel
public import NcCubic.PaperFixedPoints

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient Family ProjectiveAut
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def FixedStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (F : Equation (n+2) ℂ),
    let h : 0 < n+2 := by omega
    let G := presentation F h
    GeometricAction F (by omega) ∧
    (∃ C : BigFppfSite.{0}, Suitable C G) ∧
    ∀ (C : BigFppfSite.{0}) (H : Suitable C G),
      H.FiniteTypeDM ∧ Chart G H.atlas ∧
      ∃ e : Quotient (ComponentOrbit.orbit (underlying F h)) ≃
          irreducibleComponents H.points,
        ∀ Z : irreducibleComponents (Poisson F).left, (e ⟦Z⟧).val = H.atlas '' Z.val

theorem fixed_of_dm (hd : ∀ (n : ℕ), 3 ≤ n → ∀ (F : Equation (n+2) ℂ)
    (C : BigFppfSite.{0}) (H : Suitable C (presentation F (Nat.succ_pos (n+1)))),
    H.DM ∧ H.HasModel) : FixedStatement := by
  intro n hn F h G
  refine ⟨geometricAction F (by omega), exists_site G, ?_⟩
  intro C H
  obtain ⟨hm,hx⟩ := hd n hn F C H
  exact ⟨⟨hm,hx,AutStack.finiteType_fixed F h H⟩,stackChart F H,
    stackComponents F H,stackComponents_image F H⟩

end NcCubic.Paper
