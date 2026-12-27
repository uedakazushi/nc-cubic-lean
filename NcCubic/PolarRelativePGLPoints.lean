/- The unique point of the projective residual gerbe maps to
the class of the chosen cubic. The set-theoretic fibre is also
computed by the same fixed groupoid. -/
module
public import NcCubic.PolarRelativePGLGerbe
public import NcCubic.PolarRelativeFibrePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false


open SchemeOrbit Family RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (F : Equation (n+1) ℂ)

def cubicPoint : s.cubic.points :=
  s.cubic.atlas ((point F hN ≫ baseMap hN).left basePoint)

abbrev residualPoints := mapPoints (h.residual F) s.cubic (stabilizer F hN)
abbrev forgetPoints := mapPoints s.pair s.cubic (forgetProjective hN).hom

theorem residual_value (z : (h.residual F).points) : residualPoints s h F z = cubicPoint s F := by
  rw [(h.residual_subsingleton F).elim z ((h.residual F).atlas basePoint)]
  exact map_atlas (h.residual F) s.cubic (stabilizer F hN) basePoint

theorem residual_range : Set.range (residualPoints s h F) = {cubicPoint s F} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact residual_value s h F z
  rintro (rfl : x = cubicPoint s F)
  exact ⟨(h.residual F).atlas basePoint,residual_value s h F _⟩

theorem fixed_fibre_points
    {i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid}
    {p : (ProjectiveAut.presentation F hN).Hom (gerbe F)}
    (e : Cartesian i p (forgetProjective hN).hom (stabilizer F hN))
    (hi : FullyFaithful i) :
    Function.Injective (mapPoints (h.fixed F) s.pair i) ∧
    Set.range (mapPoints (h.fixed F) s.pair i) = forgetPoints s ⁻¹' {cubicPoint s F} := by
  refine ⟨mapPoints_injective (h.fixed F) s.pair hi,?_⟩
  rw [← residual_range s h F]
  exact mapPoints_range (h.fixed F) s.pair (h.residual F) s.cubic e (source_cartesian hN)

theorem fibre_points :
    ∃ e : (h.fixed F).points ≃ {z // forgetPoints s z = cubicPoint s F},
      ∃ i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid,
        ∀ x, (e x).val = mapPoints (h.fixed F) s.pair i x := by
  obtain ⟨i,p,e,hi,-⟩ := fixed_square F hN
  obtain ⟨hi,he⟩ := fixed_fibre_points s h F e hi
  let f := mapPoints (h.fixed F) s.pair i
  let g : (h.fixed F).points → {z // forgetPoints s z = cubicPoint s F} :=
    fun x => ⟨f x,Set.ext_iff.mp he (f x) |>.mp ⟨x,rfl⟩⟩
  refine ⟨Equiv.ofBijective g ⟨fun _ _ e => hi (congrArg Subtype.val e),?_⟩,i,fun _ => rfl⟩
  intro z
  obtain ⟨x,hx⟩ := (Set.ext_iff.mp he z.val).mpr z.property
  exact ⟨x,Subtype.ext hx⟩

end Projective
end NcCubic.Paper.RelativeFibre
