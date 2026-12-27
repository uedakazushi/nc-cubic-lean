/- Directly on the PGL presentations, the base change at a chosen
smooth cubic is the fixed Jacobi scheme. The full subgroupoid on its
isomorphism class pulls back to the prescribed fixed action. -/
module
public import NcCubic.PolarRelativeComposite
public import NcCubic.PolarRelativeGerbe
public import NcCubic.PaperRelativePGLSquare

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open Stacks.Groupoids
attribute [local instance] autGrp ptGrp
namespace Projective
open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}


abbrev cubic := composite (schemeToCubic F hN).hom (baseFraming hN).comparison.hom
abbrev pair := composite (schemeToPair F hN).hom (pairFraming hN).comparison.hom
abbrev stabilizer := composite (gerbeToCubic F hN).hom (baseFraming hN).comparison.hom

theorem projective_fibre :
    IsPullback (inclusion F hN ≫ pairMap hN) (toPoint (Poisson F))
      (forgetPairs (n + 1)) (point F hN ≫ baseMap hN) :=
  (fibre F hN).paste_horiz (object_square hN)

theorem scheme_fibre :
    IsPullback (inclusion F hN ≫ pairMap hN).left (Poisson F).hom
      (forgetPairs (n + 1)).left (point F hN ≫ baseMap hN).left :=
  (projective_fibre F hN).map (Over.forget Base)

theorem source_cartesian : SourceCartesian (forgetProjective hN).hom :=
  same_pullback (forgetProjective hN) rfl

theorem point_square :
    Cartesian (pair F hN) (schemeToPoint (Poisson F)).hom (forgetProjective hN).hom
      (cubic F hN) :=
  (point_cartesian F hN).paste (cartesian hN)

theorem full : FullyFaithful (stabilizer F hN) :=
  (gerbe_full F hN).comp (baseFraming hN).fullyFaithful

theorem fixed_square :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid)
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (forgetProjective hN).hom (stabilizer F hN) ∧
      FullyFaithful i ∧ SourceCartesian p := by
  obtain ⟨i,p,e,hi,hp⟩ := presentation_cartesian F hN
  exact ⟨_,p,e.paste (cartesian hN),hi.comp (pairFraming hN).fullyFaithful,hp⟩

end Projective
end NcCubic.Paper.RelativeFibre
