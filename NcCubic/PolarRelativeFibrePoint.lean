/- The underlying point set of the fixed quotient is the full fibre
over the class of the cubic. The map is induced by the first leg of
the same 2-cartesian square as the stack statement. -/
module
public import NcCubic.PolarRelativeAtlasInj
public import NcCubic.PolarRelativeAtlasImage
public import NcCubic.PolarRelativeGerbePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme
attribute [local instance] autGrp
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)

abbrev forgetPoints := mapPoints h.pair h.cubic (RelativeScheme.forget hN).hom

theorem fixed_fibre_points
    {i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN)}
    {p : (ProjectiveAut.presentation F hN).Hom (gerbe F)}
    (s : Cartesian i p (RelativeScheme.forget hN).hom (gerbeToCubic F hN).hom)
    (hi : FullyFaithful i) :
    Function.Injective (mapPoints (h.fixed F) h.pair i) ∧
    Set.range (mapPoints (h.fixed F) h.pair i) = h.forgetPoints ⁻¹' {h.cubicPoint F} := by
  refine ⟨mapPoints_injective (h.fixed F) h.pair hi,?_⟩
  rw [← h.residual_range F]
  exact mapPoints_range (h.fixed F) h.pair (h.residual F) h.cubic s
    (RelativeScheme.forget_pullback hN)

theorem fibre_points :
    ∃ e : (h.fixed F).points ≃ {z // h.forgetPoints z = h.cubicPoint F},
      ∃ i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN),
        ∀ x, (e x).val = mapPoints (h.fixed F) h.pair i x := by
  obtain ⟨i,p,s,hi,-⟩ := presentation_cartesian F hN
  obtain ⟨hi,he⟩ := h.fixed_fibre_points F s hi
  let f := mapPoints (h.fixed F) h.pair i
  let g : (h.fixed F).points → {z // h.forgetPoints z = h.cubicPoint F} :=
    fun x => ⟨f x,Set.ext_iff.mp he (f x) |>.mp ⟨x,rfl⟩⟩
  refine ⟨Equiv.ofBijective g ⟨fun _ _ e => hi (congrArg Subtype.val e),?_⟩,i,fun _ => rfl⟩
  intro z
  obtain ⟨x,hx⟩ := (Set.ext_iff.mp he z.val).mpr z.property
  exact ⟨x,Subtype.ext hx⟩

end Sites
end NcCubic.Paper.RelativeFibre
