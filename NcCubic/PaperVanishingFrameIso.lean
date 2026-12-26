/- The chart frame trivializes the whole line sheaf over every
subopen of the chart. -/
module

public import NcCubic.PaperVanishingFrame

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjTrivialization
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top
variable {r n : ℕ} (Z : Variety r n) (t : ℤ) (a : Idx r)
    {W : Z.scheme.Opens} (ha : W ≤ Z.U a)

def frameUnit :
    (SheafOfModules.unit (Z.scheme.ringCatSheaf.over W)).val ≅
      ((Z.line t).over W).val :=
  PresheafOfModules.isoMk
    (fun V => (trivializingEquiv Z.grading (Join.degree Z.ideal a) t
      ((leOfHom V.unop.hom).trans ha)).toModuleIso)
    (fun {_ _} _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)))

def frameIso : (Z.line t).over W ≅ SheafOfModules.unit (Z.scheme.ringCatSheaf.over W) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (Z.frameUnit t a ha).symm

theorem frameIso_one :
    ((Z.frameIso t a ha).inv.val.app (op (Over.mk (𝟙 W)))).hom (1 : Γ(Z.scheme,W)) =
      Z.frame t a ha := by
  change (1 : Γ(Z.scheme,W)) • Z.frame t a ha = _
  exact one_smul _ _

end NcCubic.Paper.LowTwist.Variety
