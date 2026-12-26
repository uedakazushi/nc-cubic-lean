/- Scheme-theoretic inclusions for the rank zero locus.
The chart criteria hold over every quotient of a standard affine open. -/
module

public import NcCubic.PaperSupportLoci

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open MvPolynomial AlgebraicGeometry Degeneracy
open BlockRank (Potentials Poly)
open PlaneGradient (total total_homogeneous)
open CriticalCover (SmoothPlanes allGrad)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {R : Type} [CommRing R] (A : Array k R) (x : Point k m R)

theorem factors_one (S : Finset (Fin k)) (c : R) :
    factors A S 1 c ↔ ∀ s ∈ S, ∀ i, c * A s i = 0 := by
  refine ⟨fun h s hs i => ?_,fun h I hI hc u => ?_⟩
  · simpa using h {s} (Finset.singleton_subset_iff.mpr hs) (by simp) (fun _ => i)
  · obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp hc
    simpa using h s (Finset.singleton_subset_iff.mp hI) (u s)

def ZeroEquations : Prop :=
  (∀ j s i, x (.inr j) * A s i = 0) ∧
  (∀ t l s, s ≠ t → ∀ i, x (.inl (t,l)) * A s i = 0) ∧
  ∀ s, radial A x s = 0

theorem zero_iff : conditions A Finset.univ 1 x ↔ ZeroEquations A x := by
  rw [conditions_succ A _ 0]
  simp [ZeroEquations, factors_one]

variable {f : Potentials k m} (h : SmoothPlanes f) (a : BlockIndex k m) (J : Ideal (sections a))

theorem chart_deg_zero :
    (degeneration h 0).ideal (chart a) ≤ J ↔
      ZeroEquations (values (test a J) (total f)) (coords (test a J)) := by
  rw [degeneration, ambientIdeal, cut_test, ← zero_iff, ← equations_le]
  rfl

theorem chart_delta :
    (delta h).ideal (chart a) ≤ J ↔ ∀ s, Critical (values (test a J) (total f)) s := by
  rw [delta, chart_cut]
  exact ⟨fun h' t i => h' (t,i),fun h' i => h' i.1 i.2⟩

theorem chart_elliptic (s : Fin k) :
    (elliptic h s).ideal (chart a) ≤ J ↔
      CenterZero (coords (test a J)) ∧ (∀ t, t ≠ s → OffBlock (coords (test a J)) t) ∧
      radial (values (test a J) (total f)) (coords (test a J)) s = 0 := by
  rw [elliptic, chart_join]
  simp [OnJoin]

theorem deg_le_delta :
    (degeneration h 0).ideal (chart a) ≤ (delta h).ideal (chart a) := by
  let J := (delta h).ideal (chart a)
  have hv := (chart_delta h a J).mp le_rfl
  exact (chart_deg_zero h a J).mpr ⟨fun _ s i => by rw [hv s i, mul_zero],
    fun _ _ s _ i => by rw [hv s i, mul_zero],fun s => (hv s).radial_zero _⟩

theorem deg_le_elliptic (s : Fin k) :
    (degeneration h 0).ideal (chart a) ≤ (elliptic h s).ideal (chart a) := by
  let J := (elliptic h s).ideal (chart a)
  obtain ⟨hu,hx,hp⟩ := (chart_elliptic h a J s).mp le_rfl
  refine (chart_deg_zero h a J).mpr ⟨fun j _ _ => by rw [hu j,zero_mul],?_,?_⟩
  · intro t l u hut i
    by_cases ht : t = s
    · subst t
      rw [critical_of_off h (test a J) hu u (hx u hut) i,mul_zero]
    · rw [hx _ ht l,zero_mul]
  · intro t
    by_cases ht : t = s
    · exact ht.symm ▸ hp
    · exact (hx _ ht).radial_zero _

theorem hyp_le_elliptic (s : Fin k) :
    (hypersurface h).ideal (chart a) ≤ (elliptic h s).ideal (chart a) := by
  let J := (elliptic h s).ideal (chart a)
  obtain ⟨hu,hx,hp⟩ := (chart_elliptic h a J s).mp le_rfl
  rw [hypersurface, cubicIdeal, chart_cut]
  intro _
  rw [total_on_plane h (test a J) s hu hx]
  exact (radial_iff h (test a J) hu s).mp hp

end NcCubic.Paper.DegeneracySupport
