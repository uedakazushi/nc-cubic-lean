/- Scheme-smooth closed subschemes give formally smooth affine quotients. -/
module
public import NcCubic.LiftingAffine
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Geometry.AffineSmoothness

variable {X : Scheme} (f : X ⟶ pt) (I : X.IdealSheafData)

theorem affine_smooth (U : X.affineOpens) [Smooth (I.subschemeι ≫ f)] :
    letI : Algebra ℂ Γ(X,U.1) := (coefficientMap f U.1).toAlgebra
    Algebra.FormallySmooth ℂ (Γ(X,U.1) ⧸ I.ideal U) := by
  let V := I.subschemeι ⁻¹ᵁ U.1
  let : Algebra ℂ Γ(X,U.1) := (coefficientMap f U.1).toAlgebra
  let : Algebra ℂ Γ(I.subscheme,V) := (coefficientMap (I.subschemeι ≫ f) V).toAlgebra
  let g : Γ(X,U.1) →ₐ[ℂ] Γ(I.subscheme,V) :=
    { (I.subschemeι.app U.1).hom with commutes' := pull_const f I.subschemeι U.1 }
  have : Algebra.Smooth ℂ Γ(I.subscheme,V) :=
    sections_smooth _ _ (U.2.preimage I.subschemeι)
  have h : RingHom.ker g = I.ideal U := I.ker_subschemeι_app U
  rw [← h]
  exact Algebra.FormallySmooth.of_equiv
    (Ideal.quotientKerAlgEquivOfSurjective (f := g) (I.subschemeι_app_surjective U)).symm

end NcCubic.Paper.Lifting
