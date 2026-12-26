/- The equations of K_s, Δ and Z are independently varied at every
projective solution. No independence at the vertex is required. -/
module

public import NcCubic.PaperZeroCICenter
public import NcCubic.PaperZeroCIVariations

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial CriticalCover
open Parametric (ParameterRank)
open BlockRank (Potentials Poly)

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

include h

theorem block_rank (s : Fin k) :
    ParameterRank (fun i => blockMap s i f) (fun i t => blockMap s i (basis k m t)) := by
  intro L _ _ p φ hx hz c hc i
  have hu : ∃ j, φ (X (.inr j)) ≠ 0 := by
    by_contra! hu
    obtain ⟨a,ha⟩ := hx
    exact ha (block_vertex h p φ hu s hz a)
  obtain ⟨j,hj⟩ := hu
  have he := Parametric.variations (basis k m) (blockMap s) φ c hc (blockDirection s i j)
  have hc' : c i * φ (X (.inr j))^2 = 0 := by
    simpa [block_change,apply_ite] using he
  exact (mul_eq_zero.mp hc').resolve_right (pow_ne_zero _ hj)

theorem delta_rank :
    ParameterRank (fun i => gradMap i f) (fun i t => gradMap i (basis k m t)) := by
  intro L _ _ p φ hx hz c hc i
  obtain ⟨j,hj⟩ := active_center h p φ hx hz
  have he := Parametric.variations (basis k m) gradMap φ c hc (blockDirection i.1 i.2 j)
  have hc' : c i * φ (X (.inr j))^2 = 0 := by
    simpa [grad_change,apply_ite] using he
  exact (mul_eq_zero.mp hc').resolve_right (pow_ne_zero _ hj)

theorem z_rank (hk : 0 < k) :
    ParameterRank (fun i => zMap i f) (fun i t => zMap i (basis k m t)) := by
  intro L _ _ p φ hx hz c hc
  obtain ⟨j,hj⟩ := active_center h p φ hx (fun i => hz (.inl i))
  let s : Fin k := ⟨0,hk⟩
  have he := Parametric.variations (basis k m) zMap φ c hc (centralDirection s j)
  have hc' : c (.inr ()) * φ (X (.inr j))^3 = 0 := by
    simpa [zMap,Fintype.sum_sum_type,grad_central,total_central] using he
  have hz' := (mul_eq_zero.mp hc').resolve_right (pow_ne_zero _ hj)
  rintro (i | ⟨⟩)
  · refine delta_rank h L p φ hx (fun i => hz (.inl i)) (fun i => c (.inl i)) ?_ i
    intro t
    simpa [Fintype.sum_sum_type,zMap,hz'] using hc t
  · exact hz'

end NcCubic.Paper.ResidualZero
