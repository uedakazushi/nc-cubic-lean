/- The summands in the zero scheme are pairwise disjoint. -/
module

public import NcCubic.PaperSupportLoci

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open MvPolynomial AlgebraicGeometry Degeneracy
open BlockRank (Potentials)
open CriticalCover (SmoothPlanes)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

theorem not_all_zero (x : space k m) (hu : CenterZero (coords (residue x)))
    (hx : ∀ t, OffBlock (coords (residue x)) t) : False := by
  obtain ⟨i,hi⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X x
  apply (Proj.mem_basicOpen _ _ _).mp hi
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rcases i with ⟨s,i⟩ | j
  · exact hx s i
  · exact hu j

theorem disjoint_delta (s : Fin k) : delta h ⊔ elliptic h s = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup]
  refine eq_bot_iff.mpr ?_
  intro x hx
  obtain ⟨hd,he⟩ := hx
  let _ := x.isPrime
  have hu := ((mem_join h x {s}).mp he).1
  exact (not_all_zero x hu (fun t => off_of_critical h _ hu t ((mem_delta h x).mp hd t))).elim

theorem disjoint_elliptic {s t : Fin k} (hne : s ≠ t) : elliptic h s ⊔ elliptic h t = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup]
  refine eq_bot_iff.mpr ?_
  intro x hx
  obtain ⟨hs,ht⟩ := hx
  obtain ⟨hu,hxs,_⟩ := (mem_join h x {s}).mp hs
  obtain ⟨_,hxt,_⟩ := (mem_join h x {t}).mp ht
  refine (not_all_zero x hu ?_).elim
  intro u
  by_cases h : u = s
  · exact hxt _ (by simp [h,hne])
  · exact hxs _ (by simpa)

theorem disjoint_residual (s : Fin k) : residual h ⊔ elliptic h s = ⊤ := by
  rw [residual,sup_assoc,disjoint_delta,sup_top_eq]

end NcCubic.Paper.DegeneracySupport
