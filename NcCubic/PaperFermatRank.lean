/- On a dense principal open of each Fermat component, every complex
point has generic Poisson rank twice the number of parts. -/
module
public import NcCubic.PaperFermatGeometry

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry JacobiRestriction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 3 ≤ n) (ρ : Partition (n+2))

def Rank (P : Trivector (n+2)) (B : StructureSheafBracket (variety n)) : Prop :=
  ChartEvaluation.GenericRanks (inclusion n) (cubic (n+2)) P (homogeneous _)
    (cubicIdeal n) (contractionProjectiveBracket (cubic (n+2)) P (homogeneous _))
    B (2*count ρ)

include hn in
theorem chart_rank_standard (w : ChartVar ρ → ℂ) (hw : OpenWeights ρ w)
    (B : StructureSheafBracket (variety n))
    (hB : ∀ U a b, B.bracket U a b = (hypersurfaceGlobalBracket (inclusion n) (cubic (n+2))
      (parameter (chart ρ w)) (homogeneous _) (cubicIdeal n)).bracket U a b) :
    Rank ρ (parameter (chart ρ w)) B := by
  obtain ⟨f,hf,hs⟩ := adapted_sum ρ w (by omega) hw
  exact ChartEvaluation.genericRanks (inclusion n) (cubic (n+2)) _ (homogeneous _)
    (cubicIdeal n) (by omega) (cubic_ne (by omega)) B hB
    (k := count ρ) (m := center ρ) (parts_pos ρ (by omega)) (total ρ)
    (adapted ρ w hw) f hf (adapted_tensor ρ w hw) hs

theorem chart_rank (w : ChartVar ρ → ℂ) (hw : OpenWeights ρ w) :
    Rank ρ (parameter (chart ρ w))
      (algebraicBivectorBracket (structureMap n) (realize hn (parameter (chart ρ w)))) :=
  Nonelliptic.property_of_standard (inclusion n) (cubic (n+2)) (homogeneous _) (cubicIdeal n)
    _ (realize hn _) (realize_standard hn _) (Rank ρ (parameter (chart ρ w)))
    (chart_rank_standard hn ρ w hw)

theorem rank_at (x : Fixed (n+2) →ₐ[ℂ] ℂ)
    (hx : complexPoint x ∈ bigCell (by omega) ρ) :
    Rank ρ (tensor x) (algebraicBivectorBracket (structureMap n) (realize hn (tensor x))) := by
  obtain ⟨w,hw,he⟩ := complex_big_chart _ ρ x hx
  rw [tensor,← he]
  exact chart_rank hn ρ w hw

end NcCubic.Paper.Fermat
