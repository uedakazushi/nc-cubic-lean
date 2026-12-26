/- The nonzero operation on the structure sheaf and the global bivector
representing it, using actual exterior powers even on a singular scheme. -/
module
public import NcCubic.PaperToricWedge
public import NcCubic.Geometry.CanonicalImmersionBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.VectorFields
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}

def HasPoisson (f : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (B : StructureSheafPoisson X) (π : AlgebraicBivector f),
    B.IsRelative f ∧ (∃ (U : X.Opens) (a b : Γ(X,U)), B.bracket U a b ≠ 0) ∧
    π ≠ 0 ∧ BivectorSatisfiesJacobi f π ∧
    B.toStructureSheafBracket = algebraicBivectorBracket f π

theorem hasPoisson {D E : Fields f} (h : Independent D E)
    (hj : BivectorSatisfiesJacobi f (wedge D E)) : HasPoisson f := by
  let B := algebraicBivectorBiderivation f (wedge D E)
  let P : StructureSheafPoisson X := { B with jacobi := hj }
  refine ⟨P,wedge D E,algebraicBivectorBiderivation_isRelative f (wedge D E),?_,
    nonzero h,hj,rfl⟩
  obtain ⟨U,a,b,hne⟩ := h
  exact ⟨U,a,b,fun eq => hne ((wedge_apply D E U a b).symm.trans eq)⟩

end NcCubic.Paper.VectorFields
