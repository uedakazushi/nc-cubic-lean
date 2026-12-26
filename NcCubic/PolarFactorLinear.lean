/- From the algebraic rank-one factorization criterion to projective
linearity. This implication does not assume any Picard group computation. -/
module
public import NcCubic.PolarFactorMatrix
public import NcCubic.PolarLinear
public import NcCubic.PolarDepthCone

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open Family LinearAction MvPolynomial CategoryTheory

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)
    (split : ∀ {ι : Type} [Fintype ι] (d : ℕ) (A : ι → ι → S (n+1)),
      0 < d → (∀ i j, (A i j).IsHomogeneous d) →
      RankOne (fun i j => Q F (A i j)) →
      vertex F ≤ (entries (fun i => Q F (A i i))).radical → Splits F A)
include hN split

theorem lift_of_split (φ : Aut (over F)) : ∃ d p, Lift F φ p d := by
  have hn : 3 ≤ n+1 := by omega
  obtain ⟨q,hq⟩ := chart_exists F φ hn
  obtain ⟨ι,f,d,p,hp⟩ := uniform_charts F φ hn
  have hs := split d (table p) hp.pos (fun i j => hp.hom j.1 i.2) hp.minors hp.diagonal
  obtain ⟨v,hv,h⟩ := hp.generator hn hs hq
  obtain ⟨d',p',hh,he,hf⟩ := hq.globalize hn (local_depth F hN) hv h
  exact ⟨d',p',hh,he,hf⟩

theorem linear_of_split : Linear F := by
  intro φ
  obtain ⟨d,p,hp⟩ := lift_of_split F hN split φ
  obtain ⟨e,q,hq⟩ := lift_of_split F hN split φ⁻¹
  have he := hp.degree_one (by omega) (local_depth F hN) hq
  subst d
  exact hp.linear

end NcCubic.Paper.Polar.Formal
