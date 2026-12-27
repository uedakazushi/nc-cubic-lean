/- The stabilizer presentation is an étale groupoid with a single
stack point, whose image is the class of the chosen equation. -/
module
public import NcCubic.PolarRelativeStack
public import NcCubic.PolarRelativeAtlasPoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family
attribute [local instance] autGrp
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}

theorem gerbe_source_etale (F : Equation (n+1) ℂ) :
    Etale (gerbe F).source.left ∧ IsFinite (gerbe F).source.left := by
  let := ProjectiveAut.finite_group F (Nat.succ_pos n)
  rw [← gerbe_relation]
  exact ⟨source_etale _ _,source_finite _ _⟩

def basePoint : Base := Classical.arbitrary (PrimeSpectrum ℂ)

namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)

def cubicPoint : h.cubic.points := h.cubic.atlas ((point F hN).left basePoint)

abbrev residualPoints := mapPoints (h.residual F) h.cubic (gerbeToCubic F hN).hom

theorem residual_subsingleton : Subsingleton (h.residual F).points := by
  let _ : Subsingleton (gerbe F).objects.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  exact (h.residual F).atlas_onto.subsingleton

theorem residual_value (z : (h.residual F).points) : h.residualPoints F z = h.cubicPoint F := by
  rw [(h.residual_subsingleton F).elim z ((h.residual F).atlas basePoint)]
  exact map_atlas (h.residual F) h.cubic (gerbeToCubic F hN).hom basePoint

theorem residual_range : Set.range (h.residualPoints F) = {h.cubicPoint F} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact h.residual_value F z
  rintro (rfl : x = h.cubicPoint F)
  exact ⟨(h.residual F).atlas basePoint,h.residual_value F _⟩

end Sites
end NcCubic.Paper.RelativeFibre
