/- Every closed point of the scheme hypersurface comes from a nonzero
complex vector. Specialize the graded prime in the affine cone away
from one nonvanishing coordinate. -/
module
public import NcCubic.PaperLinearActionPoints
public import NcCubic.PaperHomogeneousDominance

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (F : Equation N ℂ)

theorem closed_ambient (p : ProjectiveSpectrum (homogeneousSubmodule (Fin N) ℂ))
    (hp : IsClosed {p}) (i : Fin N) (hi : X i ∉ p.asHomogeneousIdeal) :
    ∃ (x : Fin N → ℂ) (hx : x ≠ 0), ambientPoint x hx = p := by
  let I := p.asHomogeneousIdeal.toIdeal
  have : I.IsPrime := p.isPrime
  have hn : Ideal.Quotient.mk I (X i) ≠ 0 := fun h => hi (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨e,he⟩ := Homogeneous.separates hn
  let r := e.comp (Ideal.Quotient.mkₐ ℂ I)
  let x : Fin N → ℂ := fun j => r (X j)
  have hx : x ≠ 0 := fun hz => he (congrFun hz i)
  have heq : eval x = r.toRingHom := by
    ext
    · exact (eval_C _).trans (r.commutes _).symm
    · exact eval_X _
  have hle : I ≤ RingHom.ker (eval x) := by
    intro a ha
    rw [heq,RingHom.mem_ker]
    exact (congrArg e (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero e)
  have hsub : p ≤ ambientPoint x hx := by
    change p.asHomogeneousIdeal ≤ (RingHom.ker (eval x)).homogeneousCore _
    exact p.asHomogeneousIdeal.toIdeal_homogeneousCore_eq_self.symm.le.trans
      (Ideal.homogeneousCore_mono _ hle)
  refine ⟨x,hx,?_⟩
  have hm := (ProjectiveSpectrum.le_iff_mem_closure _ p (ambientPoint x hx)).mp hsub
  rw [hp.closure_eq] at hm
  exact hm

theorem closed_point (p : F.hypersurface) (hp : IsClosed {p}) :
    ∃ (x : Fin N → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0), point F x hx h = p := by
  obtain ⟨i,hi⟩ := F.standardOpen_cover p
  let j := embedding F.form F.homogeneous
  have hc : IsClosed {j p} := by
    rw [← Set.image_singleton]
    exact j.isClosedEmbedding.isClosedMap _ hp
  obtain ⟨x,hx,he⟩ := closed_ambient (j p) hc i hi
  have hh : eval x F.form = 0 := by
    rw [← mem_ambientPoint _ hx F.homogeneous,he]
    change Ideal.Quotient.mk F.coneIdeal.toIdeal F.form ∈ p.asHomogeneousIdeal
    have hz : Ideal.Quotient.mk F.coneIdeal.toIdeal F.form = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz]
    exact p.asHomogeneousIdeal.toIdeal.zero_mem
  exact ⟨x,hx,hh,j.isClosedEmbedding.injective ((embedding_point F x hx hh).trans he)⟩

end NcCubic.Paper.LinearAction
