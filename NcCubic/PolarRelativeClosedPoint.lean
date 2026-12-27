/- Over the complex point any object of the projective cubic
atlas has a representative by a smooth homogeneous cubic equation.
This uses actual coordinates, including the scalar normalization. -/
module
public import NcCubic.PolarRelativePoint
public import NcCubic.PaperRelativePGLLocalFrames

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false


namespace Projective
variable {N : ℕ} [NeZero N] (hN : 0 < N)

theorem lift_equation (x : pt ⟶ BaseSpace hN) :
    ∃ F : Equation N ℂ, point F hN = x := by
  have : IsAffine pt.left := inferInstanceAs (IsAffine Base)
  let e := Scheme.ΓSpecIso (.of ℂ)
  let f : Global pt →+* ℂ := e.hom.hom
  have h : (algebraMap ℂ (Global pt)).comp f = RingHom.id (Global pt) := by
    change (specRingHomEquiv ℂ _ (𝟙 (Spec (.of ℂ)))).comp e.hom.hom = _
    rw [specRingHomEquiv_id]
    exact congrArg (fun k => k.hom) e.hom_inv_id
  refine ⟨(readBase hN x).base f,?_⟩
  apply (cancel_mono (baseInc hN)).mp
  apply (valueCubic N pt).injective
  rw [point_inc,value_constant]
  apply Subtype.ext
  change MvPolynomial.map (algebraMap ℂ (Global pt))
    (MvPolynomial.map f (readBase hN x).form) = (readBase hN x).form
  rw [MvPolynomial.map_map,h,MvPolynomial.map_id]

theorem lift_cubic (x : pt ⟶ Cubics N) :
    ∃ F : Equation N ℂ, point F hN ≫ baseMap hN = x := by
  have : IsAffine pt.left := inferInstanceAs (IsAffine Base)
  have : IsLocalRing (Global pt) :=
    (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv.isLocalRing
  obtain ⟨z,hz⟩ := (baseFraming hN).splits.lift x
  obtain ⟨F,rfl⟩ := lift_equation hN z
  exact ⟨F,hz⟩

end Projective
end NcCubic.Paper.RelativeFibre
