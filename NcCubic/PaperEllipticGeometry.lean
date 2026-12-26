/- Geometric conclusions for the two specified Jacobian brackets. -/
module

public import NcCubic.PaperEllipticCartier
public import NcCubic.PaperEllipticSingular
public import NcCubic.PaperEllipticModular
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open AlgebraicGeometry CategoryTheory MvPolynomial
open CriticalCover (embedding locus CompleteIntersection DualizingTwist)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)

theorem normal_sheaf : IsNormal (D hg).subscheme := by
  obtain ⟨e,_⟩ := closed_iso _ _ (divisor_ker hg)
  have := normal hg
  exact isNormal_of_smooth e.inv

/-- Each summand defines the divisor in X. We use the adjunction
identification of the dualizing sheaf with O_X(-3), and specify the
sections of O_X(3) by their local expressions G/X_a^3 and H/X_a^3
on every standard chart. -/
def Anticanonical : Prop :=
  CompleteIntersection (cubic hg) [3] ∧ DualizingTwist (cubic hg) [3] (-3) ∧
  IsClosedImmersion (inclusion hg) ∧
  inclusion hg ≫ embedding (cubic hg) = embedding (divisor hg) ∧
  Stacks.Divisors.IsEffectiveCartierDivisor (onX hg) ∧
  ∀ s, (term g s).IsHomogeneous 3 ∧
    (divisor hg).toIdeal = (cubic hg).toIdeal ⊔ Ideal.span {term g s} ∧
    IsRegular (Ideal.Quotient.mk (cubic hg).toIdeal (term g s)) ∧
    ∀ a, (onX hg).ideal (slice hg a) = Ideal.span {localEquation hg a s}

theorem anti : Anticanonical hg :=
  ⟨cubic_ci hg,anticanonical hg,inferInstance,inclusion_comp hg,cartier hg,
   fun s => ⟨term_degree hg s,cubic_span hg s,regular_term hg s,fun a => principal hg a s⟩⟩

def Curves : Prop :=
  ∀ s, (embedding (axis hg s)).ker = E hg s ∧ IsIntegral (E hg s).subscheme ∧
    (∀ {R : Type} [CommRing R] (φ : S →+* R), (axis hg s).toIdeal ≤ RingHom.ker φ ↔
      φ (term g s) = 0 ∧ ∀ t, t ≠ s → ∀ i, φ (X (slot t i)) = 0) ∧
    Multiplicity hg s ∧ Nonvanishing hg s

theorem axes : Curves hg :=
  fun s => ⟨axis_ker hg s,curve_integral hg s,fun φ => axis_iff hg s φ,multiplicity hg s,
    nonvanishing hg s⟩

/-- The Pfaffian and zero scheme are given by their ambient closed
immersions. On every slice of D the 2×2 minors detect exactly the
nonsmooth primes. The reduced singular scheme and the Poisson zero
scheme coincide, including the coproduct decomposition. -/
def PurelyElliptic : Prop :=
  Smooth (ResidualZero.structureMap (cubic hg)) ∧
  DegeneracyConclusion (equation g) (degree hg) (potentials g) ∧
  rankIdeal hg 1 = D hg ∧ (embedding (divisor hg)).ker = D hg ∧
  D hg = DegeneracySupport.join (planes hg) Finset.univ ∧
  CompleteIntersection (divisor hg) [3,3] ∧ Anticanonical hg ∧
  IsReduced (D hg).subscheme ∧ IrreducibleSpace (D hg).subscheme ∧ IsNormal (D hg).subscheme ∧
  (∀ (a : Coord) (q : Ideal (S ⧸ ideal hg a)) [q.IsPrime],
    ¬Algebra.IsSmoothAt ℂ q ↔ ∀ i, minors g i ∈ primeOver hg a q) ∧
  (singular hg).radical = rankIdeal hg 0 ∧ IsReduced (rankIdeal hg 0).subscheme ∧
  rankIdeal hg 0 = E hg 0 ⊓ E hg 1 ∧ DegeneracySupport.Splits (rankIdeal hg 0) (E hg) ∧
  Curves hg

theorem purelyElliptic : PurelyElliptic hg := by
  have := integral_sheaf hg
  exact ⟨smooth hg,degeneracyConclusion (degree hg) (isolated hg) (planes hg).1 rfl,
    pfaffian hg,divisor_ker hg,divisor_join hg,divisor_ci hg,anti hg,inferInstance,
    inferInstance,normal_sheaf hg,singular_chart hg,singular_reduction hg,zero_reduced hg,
    zero_pair hg,zero_splits hg,axes hg⟩

end NcCubic.Paper.Split
