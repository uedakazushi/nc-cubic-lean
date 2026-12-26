/- A-v66, lem:pg-critical-cover. -/
module

public import NcCubic.PaperCoverFiber
public import NcCubic.PaperCoverAdjunction

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
attribute [local instance] MvPolynomial.gradedAlgebra
open BlockRank (Potentials)
open TopologicalSpace CategoryTheory.Limits

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

def quadraticType (a : ℕ) := List.replicate (3*a) 2

theorem delta_ci : CompleteIntersection (deltaIdeal h) (quadraticType k) := by
  have hc := quadrics_ci _ _ (total_quadrics h)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm k 3] at hc
  exact hc

theorem partial_ci (L : Finset (Fin k)) :
    CompleteIntersection (partialIdeal h L) (quadraticType L.card) := by
  have hc := quadrics_ci _ _ (partial_quadrics h L)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm L.card 3] at hc
  exact hc

theorem degree_quadraticType {a d : ℕ} {σ : Type} [Fintype σ] {I : GrIdeal σ}
    (hc : CompleteIntersection I (quadraticType a)) (hcard : Fintype.card σ = 3*a+d+1) :
    HasDegree I.toIdeal d (8^a) := by
  have hdeg := hc.degree (k := d) (by simpa [quadraticType] using hcard)
  rw [quadraticType, List.prod_replicate, pow_mul] at hdeg
  exact hdeg

theorem card_ambient (k m : ℕ) : Fintype.card (BlockIndex k m) = 3*k + m := by
  simp [BlockIndex, Nat.mul_comm k 3]

theorem card_remaining (L : Finset (Fin k)) (m : ℕ) :
    3*L.card + Fintype.card (Remaining L m) = 3*k + m := by
  have hcard := Fintype.card_congr (partition L m)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Nat.mul_comm L.card 3, card_ambient] at hcard
  exact hcard

/-- The critical intersection Γ_L, including the cases with no central
variables and the subset with no equations. -/
def PartialData (L : Finset (Fin k)) : Prop :=
  CompleteIntersection (partialIdeal h L) (quadraticType L.card) ∧
    (Nonempty (locus (partialIdeal h L)) ↔ 3*L.card < 3*k + m) ∧
    (Nonempty (locus (partialIdeal h L)) →
      topologicalKrullDim (locus (partialIdeal h L)) =
        ((3*k + m - 1 - 3*L.card : ℕ) : WithBot ℕ∞) ∧
      HasDegree (partialIdeal h L).toIdeal (3*k + m - 1 - 3*L.card) (8^L.card))

theorem partial_data (L : Finset (Fin k)) : PartialData h L := by
  have hp := partial_cover h L
  have hne := hp.nonempty_iff (by positivity)
  have hcard := card_remaining L m
  refine ⟨partial_ci h L,hne.trans ?_,fun hz => ?_⟩
  · rw [← Fintype.card_pos_iff]
    omega
  · have ht := hne.mp hz
    have hpos := Fintype.card_pos_iff.mpr ht
    constructor
    · rw [hp.dimension (by positivity), Nat.card_eq_fintype_card,
        show Fintype.card (Remaining L m) - 1 = 3*k + m - 1 - 3*L.card by omega]
    · exact degree_quadraticType (partial_ci h L) (by rw [card_ambient]; omega)

theorem delta_dualizing :
    DualizingTwist (deltaIdeal h) (quadraticType k) (3*(k : ℤ) - m) := by
  have hd := (delta_ci h).dualizing
  rw [quadraticType, List.sum_replicate, smul_eq_mul, card_ambient] at hd
  have he : ((3*k*2 : ℕ) : ℤ) - ((3*k + m : ℕ) : ℤ) = 3*(k : ℤ) - m := by
    push_cast
    ring
  rw [he] at hd
  exact hd

/-- The projections are finite flat surjections with free coordinate modules
of the indicated ranks on every central chart, and Δ is their scheme fibre
product. The degree of Δ as an embedded projective scheme is also recorded. -/
def CentralData : Prop :=
  (∀ s, FiniteFlatProjection Sum.inr (blockIdeal h s) 8) ∧
    FiniteFlatProjection Sum.inr (deltaIdeal h) (8^k) ∧
    Nonempty (IsLimit (criticalCone h)) ∧
    Nonempty (locus (deltaIdeal h)) ∧
    topologicalKrullDim (locus (deltaIdeal h)) = ((m-1 : ℕ) : WithBot ℕ∞) ∧
    HasDegree (deltaIdeal h).toIdeal (m-1) (8^k) ∧
    DualizingTwist (deltaIdeal h) (quadraticType k) (3*(k : ℤ) - m)

theorem central_data (hm : 0 < m) : CentralData h := by
  have hm' : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hp := delta_cover h
  refine ⟨block_cover h,hp,⟨criticalLimit h⟩,(hp.nonempty_iff (by positivity)).mpr hm',
    ?_,degree_quadraticType (delta_ci h) (by rw [card_ambient]; omega),delta_dualizing h⟩
  rw [hp.dimension (by positivity), Nat.card_fin]

theorem delta_empty (hm : m = 0) : IsEmpty (locus (deltaIdeal h)) := by
  subst m
  constructor
  intro x
  obtain ⟨j,_⟩ := (delta_cover h).no_base x
  exact Fin.elim0 j

end NcCubic.Paper.CriticalCover

namespace NcCubic.Paper
open CriticalCover
open BlockRank (Potentials)

/-- The critical cover lemma, including all partial complete intersections,
their projective dimensions and degrees, adjunction, and m = 0. -/
def CoverStatement : Prop :=
  ∀ {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f),
    (0 < m → CentralData h) ∧ (∀ L, PartialData h L) ∧
    (m = 0 → IsEmpty (locus (deltaIdeal h)))

theorem cover : CoverStatement :=
  fun h => ⟨central_data h,partial_data h,delta_empty h⟩

end NcCubic.Paper
