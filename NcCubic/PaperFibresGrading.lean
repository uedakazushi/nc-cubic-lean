/- The graded ring of the weighted first-integral base,
including the case without weight-one coordinates. -/
module
public import NcCubic.PaperFibresWeighted
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.JacobsonSpace
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
variable {k m K M : ℕ}

abbrev grading (k m : ℕ) := weightedHomogeneousSubmodule ℂ (weight (k := k) (m := m))
abbrev scheme (k m : ℕ) := AlgebraicGeometry.Proj (grading k m)
abbrev ambient (K M : ℕ) :=
  AlgebraicGeometry.Proj (homogeneousSubmodule (BlockIndex K M) ℂ)

theorem weight_pos (i : Base k m) : 0 < weight i := by
  cases i <;> simp [weight]

theorem homogeneous_eval {g : MvPolynomial (Base k m) ℂ} {d : ℕ}
    (hg : g.IsWeightedHomogeneous weight d) (a : ℂ) (x : Values k m) :
    eval (scale a x) g = a^d * eval x g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq => rw [map_add,ip,iq,map_add,mul_add]
  | monomial s r hr =>
    have h : ∑ i ∈ s.support, weight i * s i = d := by
      rw [← hr,Finsupp.weight_apply,Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,mul_comm]
    simp only [eval_monomial,scale,Finsupp.prod,mul_pow,← pow_mul,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,h]
    ring

theorem zero_value {g : MvPolynomial (Base k m) ℂ} {d : ℕ} (hd : 0 < d)
    (hg : g ∈ grading k m d) : eval 0 g = 0 := by
  have e : scale 0 (0 : Values k m) = 0 := scale_zero 0
  rw [← e,homogeneous_eval hg,zero_pow hd.ne',zero_mul]

theorem substitute {p : Base k m → Poly K M} (hp : Graded p) {d : ℕ}
    {g : MvPolynomial (Base k m) ℂ} (hg : g.IsWeightedHomogeneous weight d) :
    (aeval p g).IsHomogeneous d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isHomogeneous_zero _ _ _
  | add f g hf hg ih jh =>
    rw [map_add]
    exact ih.add jh
  | monomial s r hr =>
    have h : ∑ i ∈ s.support, weight i * s i = d := by
      rw [← hr,Finsupp.weight_apply,Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,mul_comm]
    rw [aeval_monomial,← h]
    exact (IsHomogeneous.prod s.support (fun i => p i ^ s i) (fun i => weight i * s i)
      (fun i _ => (hp i).pow _)).C_mul _

def gradedMap (p : Base k m → Poly K M) (hp : Graded p) :
    grading k m →+*ᵍ homogeneousSubmodule (BlockIndex K M) ℂ :=
  ⟨(aeval p).toRingHom,fun {_ _} hg => substitute hp hg⟩

theorem gradedMap_eval (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (g : MvPolynomial (Base k m) ℂ) :
    eval x (gradedMap p hp g) = eval (values p x) g := by
  change eval x (aeval p g) = eval (fun i => eval x (p i)) g
  simpa only [aeval_eq_eval,← aeval_eq_bind₁] using aeval_bind₁ x p g

end NcCubic.Paper.Fibres.Weighted
