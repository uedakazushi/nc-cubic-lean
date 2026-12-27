/- Logarithmic differentials in the actual exterior algebra sheaf.
The inverse factors are ordinary regular functions on the unit locus. -/
module
public import NcCubic.PaperLogSectionsPullForms
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ} {U : X.Opens}

def wedge (M : X.Modules) (p : ℕ) (U : X.Opens) :
    ⋀[Γ(X,U)]^p Γ(M,U) →ₗ[Γ(X,U)] Γ(Scheme.Modules.exteriorPower M (p : ℤ),U) :=
  (Scheme.Modules.exteriorAlgebra M).toPresheafGradedAlgebra.extCmpSections
    (Scheme.Modules.exteriorGenerator M).val
    (fun V x => (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra M).1 V x) p (op U)

theorem wedge_ιMulti (M : X.Modules) (v : Fin p → Γ(M,U)) :
    wedge M p U (exteriorPower.ιMulti Γ(X,U) p v) = Pullback.product M p v :=
  (Scheme.Modules.exteriorAlgebra M).toPresheafGradedAlgebra.extCmpSections_ιMulti
    (Scheme.Modules.exteriorGenerator M).val
    (fun V x => (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra M).1 V x) p (op U) v

def logWedge (q u : Fin p → Γ(X,U)) : Γ(differentialForms f p,U) :=
  Pullback.product (Scheme.Hom.relativeDifferentials f) p
    (fun i => u i • (Scheme.Hom.universalRelativeDerivation f).d (X := op U) (q i))

theorem logWedge_eq (q u : Fin p → Γ(X,U)) :
    logWedge f q u = (∏ i, u i) • basicForm f p q := by
  let v := fun i => (Scheme.Hom.universalRelativeDerivation f).d (X := op U) (q i)
  let M := Scheme.Hom.relativeDifferentials f
  change Pullback.product M p (fun i => u i • v i) = _ • Pullback.product M p v
  rw [← wedge_ιMulti,← wedge_ιMulti,AlternatingMap.map_smul_univ,map_smul]

end NcCubic.Paper.Log.Sections
