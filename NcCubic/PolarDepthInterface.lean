/- A finite-order extension criterion for polynomial matrices. -/
module
public import NcCubic.PolarDepthPowers

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N : ℕ} {ι : Type}

/-- A condition on forms of degree h imposes at most b linear constraints. -/
def Large (h b : ℕ) (P : S N → Prop) : Prop :=
  ∀ (m : ℕ), b < m → ∀ u : Fin m → S N, LinearIndependent ℂ u →
    (∀ i, (u i).IsHomogeneous h) →
    ∃ p ∈ Submodule.span ℂ (Set.range u), p ≠ 0 ∧ P p

def RegularPair {T : Type} [CommRing T] (p q : T) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ ∀ a b : T, q*a = p*b → ∃ c, p*c = a

def RankOne {T : Type} [CommRing T] (A : ι → ι → T) : Prop :=
  ∀ i j k l, A i j * A k l = A i l * A k j

def Splits (F : Equation N ℂ) (A : ι → ι → S N) : Prop :=
  ∃ x y : ι → R F.form, ∀ i j, red F.form (A i j) = x i * y j

end NcCubic.Paper.Polar.Formal
