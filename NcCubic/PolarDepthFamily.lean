/- For the simultaneous lifting of a line and its dual, every step
imposes at most dim(Errors) linear constraints on a family. -/
module
public import NcCubic.PolarDepthSums
public import NcCubic.PolarDepthLift

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι κ : Type} {D : Atlas F ι}
variable {L : Stage D k}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 110000

abbrev Atlas.Errors (D : Atlas F ι) := ∀ b : Bool, ι → Ob (D.axis b)

theorem Atlas.finite_errors [Fintype ι] (D : Atlas F ι) : Module.Finite ℂ D.Errors := by
  let : ∀ b : Bool, Module.Finite ℂ (Ob (D.axis b)) := fun b => finite_ob _
  infer_instance

theorem Stage.constraints [Fintype κ] (hl : 0 < l) (hk : l < k)
    (u : κ → S N) (h : ∀ x, L.Good l (u x)) :
    ∃ z : κ → D.Errors, ∀ c : κ → ℂ, (∑ x, c x • z x) = 0 →
      L.inflate.Good (l+1) (∑ x, c x • u x) := by
  choose w d hw using fun x b a => h x b a
  choose z hz using fun x b a => (hw x b a).record hk
  refine ⟨z,?_⟩
  intro c hc b a
  have he : ∑ x, c x • z x b a = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun (congrFun hc b) a
  have hr := Recorded.sum (fun x => hz x b a) c
  rw [he] at hr
  exact (Writes.sum (fun x => hw x b a) c).lift hl hr

end NcCubic.Paper.Polar.Formal
