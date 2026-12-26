/- The transition system is fixed independently of the family of
input forms. A linear loss in the order suffices for lifting them. -/
module
public import NcCubic.PolarDepthPrune
public import NcCubic.PolarDepthTransitions

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι : Type} [Fintype ι] {D : Atlas F ι}
set_option maxHeartbeats 450000

theorem many (n : ℕ) (hl : 0 < l) (hk : k = l+n) (L : Stage D k) :
    ∃ M : Stage D k, ∀ m : ℕ, n*D.loss < m →
      ∀ u : Fin m → S N, LinearIndependent ℂ u → (∀ i, L.Good l (u i)) →
        ∃ p ∈ Submodule.span ℂ (Set.range u), p ≠ 0 ∧ M.Good k p := by
  induction n generalizing l L with
  | zero =>
    refine ⟨L,?_⟩
    intro m hm u hu h
    let i : Fin m := ⟨0,by omega⟩
    exact ⟨u i,Submodule.subset_span (Set.mem_range_self i),hu.ne_zero i,by
      have he : l = k := by omega
      rw [he] at h
      exact h i⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih (l := l+1) (by omega) (by omega) L.inflate
    refine ⟨M,?_⟩
    intro m hm u hu h
    obtain ⟨r,v,hr,hv,hvs,hvg⟩ := L.prune hl (by omega) u hu h
    rw [Nat.succ_mul] at hm
    obtain ⟨p,hp,hne,hg⟩ := hM r (by omega) v hv hvg
    exact ⟨p,hvs hp,hne,hg⟩

theorem approximants (D : Atlas F ι) (n h : ℕ) :
    ∃ L : Stage D (n+1), Large h (n*D.loss)
      (fun p => p.IsHomogeneous h ∧ L.Good (n+1) p) := by
  obtain ⟨M⟩ := exists_stage D (n+1) (by omega)
  obtain ⟨L,hL⟩ := many n (l := 1) (by omega) (by omega) M
  refine ⟨L,?_⟩
  intro m hm u hu hh
  obtain ⟨p,hp,hne,hg⟩ := hL m hm u hu (fun i => M.start (u i))
  have hs : Submodule.span ℂ (Set.range u) ≤ homogeneousSubmodule (Fin N) ℂ h := by
    rw [Submodule.span_le,Set.range_subset_iff]
    exact fun i => (mem_homogeneousSubmodule _ _).mpr (hh i)
  exact ⟨p,hp,hne,(mem_homogeneousSubmodule _ _).mp (hs hp),hg⟩

end NcCubic.Paper.Polar.Formal.Stage
