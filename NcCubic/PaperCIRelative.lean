/- Scalar compatibility of the descended Poisson structure for
the canonical structure morphism of the quotient Proj. -/
module
public import NcCubic.PaperCIGluing
public import NcCubic.Geometry.HypersurfaceGlobalRelative

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open AlgebraicGeometry CategoryTheory LowTwist Geometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} (Z : Variety r n)

theorem inc_over : inc Z ≫ projToSpecCoeff ℂ r = Z.proj := by
  rw [inc,CriticalCover.embedding,projToSpecCoeff,Proj.map_toSpecZero_assoc,
    ← Spec.map_comp,Variety.proj,ResidualZero.structureMap]
  apply congrArg (_ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  let a := (DirectSum.decompose (polyGrading ℂ r) (C c)) 0
  have h : (a : S r) = C c := DirectSum.decompose_of_mem_same _
    ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))
  change Ideal.Quotient.mk Z.ideal.toIdeal (a : S r) =
    Ideal.Quotient.mk Z.ideal.toIdeal (C c)
  rw [h]

theorem coeff (s : OpensIndex r) (c : ℂ) :
    AffineSmoothness.coefficientMap Z.proj (U Z s) c =
      app Z s (HomogeneousSections.constant s.1.pos s.2.property c) := by
  rw [← inc_over]
  refine (hypersurface_coefficientMap_pullback (inc Z) (positiveBasicOpen s) c).trans ?_
  exact congrArg (app Z s) (homogeneous_coefficientMap_eq_constant s.1.pos s.2.property c)

namespace Solution
variable {Z} (P : Solution Z)

theorem relative : P.data.glued.IsRelative Z.proj := by
  apply P.data.glued_relative
  intro s a c
  obtain ⟨f,rfl⟩ := surj Z s a
  change P.descended s (app Z s f) (AffineSmoothness.coefficientMap Z.proj (U Z s) c) = 0
  rw [coeff]
  erw [P.descended_map,op,sections,HomogeneousSections.bracket_constant_right,map_zero]

end Solution
end NcCubic.Paper.CIJacobian
