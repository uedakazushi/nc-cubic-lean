/- The canonical maps to the coefficient scheme, for the
weighted polynomial ring and the polynomial ring with all variables
in degree one. -/
module
public import NcCubic.PaperFibresOrdinaryWeight

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

def constants (m : ℕ) : ℂ →+* grading k m 0 where
  toFun a := ⟨C a,isWeightedHomogeneous_C _ _⟩
  map_zero' := Subtype.ext (map_zero C)
  map_add' _ _ := Subtype.ext (map_add C _ _)
  map_one' := Subtype.ext (map_one C)
  map_mul' _ _ := Subtype.ext (map_mul C _ _)

def ordinaryConstants : ℂ →+* ordinaryGrading k 0 where
  toFun a := ⟨C a,isHomogeneous_C _ _⟩
  map_zero' := Subtype.ext (map_zero C)
  map_add' _ _ := Subtype.ext (map_add C _ _)
  map_one' := Subtype.ext (map_one C)
  map_mul' _ _ := Subtype.ext (map_mul C _ _)

def toCoeff (m : ℕ) : scheme k m ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (grading k m) ≫ Spec.map (CommRingCat.ofHom (constants k m))

def ordinaryToCoeff : ordinaryScheme k ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (ordinaryGrading k) ≫ Spec.map (CommRingCat.ofHom (ordinaryConstants k))

end NcCubic.Paper.Fibres.Weighted
