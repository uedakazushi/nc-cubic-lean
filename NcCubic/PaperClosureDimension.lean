/- The projective complete intersection, with its actual dimension. -/
module
public import NcCubic.PaperClosureSection
public import NcCubic.JoinProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Join AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} {n d : ℕ}

/-- The homogeneous ideal and its scheme-theoretic complete intersection
in the projectivization of the reduced collection of variables. -/
structure CompleteIntersection (g : Fin n → RingOf σ) (I : GrIdeal σ) (d : ℕ) : Prop where
  cubic : ∀ i, (g i).IsHomogeneous 3
  generated : I.toIdeal = Ideal.span (Set.range g)
  regular : RingTheory.Sequence.IsRegular (RingOf σ) (List.ofFn g)
  prime : I.toIdeal.IsPrime
  height : I.toIdeal.height = n
  ambient : Nat.card σ = d + n + 1
  closedImmersion : IsClosedImmersion (Join.inclusion I)
  integral : IsIntegral (Join.scheme I)
  dimension : topologicalKrullDim (Join.scheme I) = d

namespace AtInfinity
variable {g : Fin n → RingOf σ} {r : RingOf σ} (h : AtInfinity g r)

def ideal (h : AtInfinity g r) : GrIdeal σ where
  toSubmodule := equations g Finset.univ
  is_homogeneous' := h.homogeneous _

include h

theorem ideal_eq : h.ideal.toIdeal = Ideal.span (Set.range g) := by
  change equations g Finset.univ = _
  simp [equations]

theorem ideal_prime : h.ideal.toIdeal.IsPrime := (h.lift _).1

theorem ideal_height [Finite σ] : h.ideal.toIdeal.height = n := by
  change (equations g Finset.univ).height = _
  rw [h.height,Finset.card_univ,Fintype.card_fin]

theorem vertex (a : σ) : X a - 1 ∉ h.ideal.toIdeal := by
  have hv : h.ideal.toIdeal ≤ RingHom.ker (eval (0 : σ → ℂ)) := by
    change equations g Finset.univ ≤ _
    apply equations_le
    intro i _
    rw [RingHom.mem_ker]
    have hz := (h.cubic i).coeff_eq_zero (show Finsupp.degree (0 : σ →₀ ℕ) ≠ 3 by simp)
    simpa [← aeval_eq_eval,aeval_zero,constantCoeff] using hz
  intro hx
  have he := RingHom.mem_ker.mp (hv hx)
  simp at he

theorem complete [Finite σ] (hd : Nat.card σ = d + n + 1) :
    CompleteIntersection g h.ideal d := by
  have := h.ideal_prime
  have hlt : h.ideal.toIdeal.height < (Nat.card σ : ℕ∞) := by
    rw [h.ideal_height,hd]
    exact_mod_cast (by omega : n < d+n+1)
  have hdim : ringKrullDim (RingOf σ ⧸ h.ideal.toIdeal) = ↑(d+1) := by
    apply eq_nat_of_add_eq (m := n)
    have he := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim
      ℂ (MvPolynomial σ ℂ) h.ideal.toIdeal h.ideal_height
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial,hd,show d+n+1=d+1+n by omega] at he
    simpa using he
  exact ⟨h.cubic,h.ideal_eq,regular h,this,h.ideal_height,hd,inferInstance,
    Join.integral h.ideal hlt,Join.proj_dimension h.ideal hdim h.vertex hlt⟩

end AtInfinity
end NcCubic.Paper.Closure
