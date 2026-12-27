/- A-v66, Proposition pg-split-elliptic. -/
module

public import NcCubic.PaperEllipticOriginal

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial
open Split (Forms Coord Basis Construction PurelyElliptic)
open ResidualZero (FixedSmooth)

/-- Both smooth plane cubics are arbitrary. There are adapted
coordinates, and the specified rank-four Poisson structure exists in
every such presentation. Its Pfaffian, reduced zero scheme, multiplicity
and modular field are computed in those same coordinates and on every
closed model of the hypersurface with this equation. -/
def EllipticStatement : Prop :=
  ∀ {g : Forms} (hg : FixedSmooth g),
    (∃ (F : CubicPolynomial 6) (b : Basis), polynomialInBasis F b = Split.equation g) ∧
    Construction hg ∧ PurelyElliptic hg ∧ Split.AtEveryModel hg

theorem elliptic : EllipticStatement := by
  intro g hg
  let e : Fin 6 ≃ Coord := Fintype.equivOfCardEq (by simp [Coord,BlockIndex])
  let b : Basis := (Pi.basisFun ℂ (Fin 6)).reindex e
  obtain ⟨F,hF⟩ := Split.adapted g b
  exact ⟨⟨F,b,hF⟩,Split.construction hg,Split.purelyElliptic hg,elliptic_original hg⟩

end NcCubic.Paper
