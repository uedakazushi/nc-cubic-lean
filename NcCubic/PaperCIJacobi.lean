/- A bracket with sufficiently many independent Casimirs has
vanishing Jacobiator: the alternating triderivation is determined
by its values in two remaining coordinates. -/
module

public import NcCubic.PaperCIDerivations

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open MvPolynomial JacobiCriterion
variable {N : ℕ} (B : PolynomialBracket ℂ (Fin N))

theorem zero_right (f : CubicPolynomial N) : B.bracket f 0 = 0 := by
  simpa only [map_zero] using B.const_right f 0

theorem jacobiator_casimir {f : CubicPolynomial N} (hf : ∀ u, B.bracket f u = 0)
    (g h : CubicPolynomial N) : jacobiator B f g h = 0 := by
  rw [jacobiator,hf,B.skew h f,hf,hf,neg_zero,zero_right,zero_right,add_zero,add_zero]

theorem repeat_zero (hs : ∀ f, B.bracket f f = 0) (f g : CubicPolynomial N) :
    jacobiator B f f g = 0 := by
  rw [jacobiator,hs,zero_right,add_zero,← B.add_right,B.skew f g,
    neg_add_cancel,zero_right]

theorem two_variables {I : Type} [Fintype I] [DecidableEq I]
    (F : I → CubicPolynomial N) (e : I ↪ Fin N) (j : Fin 2 → Fin N)
    (he : (Matrix.of fun i k => pderiv (e k) (F i)).det ≠ 0)
    (hs : ∀ f, B.bracket f f = 0)
    (hf : ∀ i u, B.bracket (F i) u = 0)
    (hz : ∀ l, l ∉ Set.range e → l ∉ Set.range j → ∀ u, B.bracket (X l) u = 0) :
    SatisfiesJacobi (bracketFromCoefficients (coefficients B)) := by
  have reduce (g h : CubicPolynomial N) (ht : ∀ i, jacobiator B (X (j i)) g h = 0)
      (f : CubicPolynomial N) : jacobiator B f g h = 0 := by
    apply determined F e he (fun u => jacobiator B u g h)
      (derivative _ (fun r => B.jacobiator_const_left r g h)
        (fun u v => B.jacobiator_add_left u v g h)
        (fun u v => B.jacobiator_mul_left u v g h))
      (fun i => jacobiator_casimir B (hf i) g h)
    intro l hl
    by_cases hk : l ∈ Set.range j
    · obtain ⟨k,rfl⟩ := hk
      exact ht k
    exact jacobiator_casimir B (hz l hl hk) g h
  intro f g h
  simp only [from_coefficients]
  change jacobiator B f g h = 0
  apply reduce
  intro u
  rw [B.jacobiator_cyclic]
  apply reduce
  intro v
  rw [B.jacobiator_cyclic]
  apply reduce
  intro w
  have hsame : w = u ∨ u = v ∨ v = w := by omega
  rcases hsame with rfl|rfl|rfl
  · exact repeat_zero B hs _ _
  · rw [B.jacobiator_cyclic]
    exact repeat_zero B hs _ _
  · rw [B.jacobiator_cyclic,B.jacobiator_cyclic]
    exact repeat_zero B hs _ _

end NcCubic.Paper.CIJacobian
