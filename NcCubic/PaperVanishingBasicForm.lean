/- Wedges of differentials in the actual exterior algebra sheaf. -/
module

public import NcCubic.Geometry.AffineCotangentSections
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open AlgebraicGeometry CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (p : ℕ)

abbrev differentialForms : X.Modules :=
  Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials f) (p : ℤ)

def basicForm {U : X.Opens} (s : Fin p → Γ(X,U)) : Γ(differentialForms f p,U) :=
  (Scheme.Modules.exteriorAlgebra (Scheme.Hom.relativeDifferentials f)).toPresheafGradedAlgebra.homogeneousProd (op U) p (fun i =>
      (Scheme.Modules.exteriorGenerator (Scheme.Hom.relativeDifferentials f)).val.app (op U)
        ((Scheme.Hom.universalRelativeDerivation f).d (X := op U) (s i)))

theorem basicForm_restrict {U V : X.Opens} (h : V ≤ U) (s : Fin p → Γ(X,U)) :
    (differentialForms f p).presheaf.map (homOfLE h).op (basicForm f p s) =
      basicForm f p (fun i => X.presheaf.map (homOfLE h).op (s i)) := by
  let Ω := Scheme.Hom.relativeDifferentials f
  let E := (Scheme.Modules.exteriorAlgebra Ω).toPresheafGradedAlgebra
  let g := Scheme.Modules.exteriorGenerator Ω
  let D := Scheme.Hom.universalRelativeDerivation f
  refine (Stacks.GradedAlgebra.homogeneousProd_naturality E
    (homOfLE h).op p (fun i => g.val.app (op U) (D.d (X := op U) (s i)))).trans ?_
  apply congrArg (E.homogeneousProd (op V) p)
  funext i
  exact ((PresheafOfModules.naturality_apply g.val (homOfLE h).op
    (D.d (X := op U) (s i))).symm.trans
    (congrArg (g.val.app (op V)) (D.d_map (homOfLE h).op (s i)).symm))

end NcCubic.Paper.LowTwist
