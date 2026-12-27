/- The actual stackification has precisely the expected point set.
No smoothness is needed for the comparison of points. -/
module
public import NcCubic.StackQuotientArrow
public import NcCubic.StackQuotientChart

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Suitable
open AlgebraicGeometry CategoryTheory Stacks.Groupoids Topology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (h : Suitable C G)

def onPoints : h.Obj → h.points := FieldChart.descend h.realization

theorem onto : Function.Surjective h.onPoints := FieldChart.onto h.realization

theorem onPoints_eq (x y : h.Obj) : h.onPoints x = h.onPoints y ↔
    proj G (h.objEquiv x) = proj G (h.objEquiv y) := by
  constructor
  · intro he
    obtain ⟨a,b,h₁,h₂,h₃⟩ := FieldChart.common h.realization (x := x) (y := y) he
    have ha := (h.proj_eq_iff (h.src a) x).mpr ⟨a,rfl,h₂⟩
    have hb := (h.proj_eq_iff (h.src a) y).mpr ⟨b,h₁.symm,h₃⟩
    exact ha.symm.trans hb
  · intro he
    obtain ⟨z,rfl,rfl⟩ := (h.proj_eq_iff x y).mp he
    exact FieldChart.invariant h.realization z

def atlas : G.objects.left → h.points := h.onPoints ∘ h.objEquiv.symm

theorem atlas_eq (x y : G.objects.left) :
    h.atlas x = h.atlas y ↔ proj G x = proj G y := by
  simp only [atlas,Function.comp_apply,onPoints_eq,Equiv.apply_symm_apply]

theorem atlas_onto : Function.Surjective h.atlas :=
  h.onto.comp h.objEquiv.symm.surjective

theorem atlas_fibres (x y : G.objects.left) :
    h.atlas x = h.atlas y ↔ ∃ z : G.arrows.left, G.source.left z = x ∧ G.target.left z = y :=
  (h.atlas_eq x y).trans (proj_eq G x y)

def orbitMap : Orbit G → h.points :=
  Quotient.lift h.atlas (fun x y e => (h.atlas_fibres x y).mpr e)

def pointsEquiv : Orbit G ≃ h.points :=
  Equiv.ofBijective h.orbitMap (by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := surjective_proj G x
      obtain ⟨b,rfl⟩ := surjective_proj G y
      exact (h.atlas_eq a b).mp
    · intro x
      obtain ⟨a,rfl⟩ := h.atlas_onto x
      exact ⟨proj G a,rfl⟩)

theorem pointsEquiv_proj (x : G.objects.left) : h.pointsEquiv (proj G x) = h.atlas x := rfl

end NcCubic.Paper.StackQuotient.Suitable
