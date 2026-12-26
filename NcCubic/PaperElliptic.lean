/- A-v66, Proposition pg-split-elliptic. -/
module

public import NcCubic.PaperEllipticGeometry
public import NcCubic.PaperEllipticPoisson

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial
open Split (Forms Coord Basis Construction PurelyElliptic)
open ResidualZero (FixedSmooth)

/-- Both smooth plane cubics are arbitrary. There are adapted
coordinates, and the specified rank-four Poisson structure exists in
every such presentation. Its Pfaffian, reduced zero scheme, multiplicity
and modular field are computed in those same coordinates. -/
def EllipticStatement : Prop :=
  ∀ {g : Forms} (hg : FixedSmooth g),
    (∃ (F : CubicPolynomial 6) (b : Basis), polynomialInBasis F b = Split.equation g) ∧
    Construction hg ∧ PurelyElliptic hg

theorem elliptic : EllipticStatement := by
  intro g hg
  let e : Fin 6 ≃ Coord := Fintype.equivOfCardEq (by simp [Coord,BlockIndex])
  let b : Basis := (Pi.basisFun ℂ (Fin 6)).reindex e
  obtain ⟨F,hF⟩ := Split.adapted g b
  exact ⟨⟨F,b,hF⟩,Split.construction hg,Split.purelyElliptic hg⟩

end NcCubic.Paper
