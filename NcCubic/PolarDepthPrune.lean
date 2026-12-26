/- Rank-nullity bounds the loss at each finite-order lifting step. -/
module
public import NcCubic.PolarDepthFamily
public import NcCubic.PolarDepthKernel

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open Family Module
variable {N k l m : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι}
variable {L : Stage D k}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 110000

def Atlas.loss (D : Atlas F ι) : ℕ := finrank ℂ D.Errors

theorem Stage.prune [Fintype ι] (hl : 0 < l) (hk : l < k)
    (u : Fin m → S N) (hu : LinearIndependent ℂ u) (h : ∀ x, L.Good l (u x)) :
    ∃ (r : ℕ) (v : Fin r → S N), m ≤ D.loss + r ∧ LinearIndependent ℂ v ∧
      Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range u) ∧
      ∀ i, L.inflate.Good (l+1) (v i) := by
  have : Module.Finite ℂ D.Errors := D.finite_errors
  obtain ⟨z,hz⟩ := L.constraints hl hk u h
  obtain ⟨r,v,hr,hv,hs,he⟩ := family_kernel u hu z
  refine ⟨r,v,hr,hv,hs,fun i => ?_⟩
  obtain ⟨c,hc,hv'⟩ := he i
  rw [hv']
  exact hz c hc

end NcCubic.Paper.Polar.Formal
