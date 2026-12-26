/- The obstruction calculations are compatible with arbitrary finite
linear combinations of the input polynomial. -/
module
public import NcCubic.PolarDepthRepair

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι κ : Type} {D : Atlas F ι}
variable {L : Stage D k} {b : Bool} {a : ι}
set_option maxHeartbeats 600000

theorem red_smul (f p : S N) (c : ℂ) : red f (c • p) = c • red f p :=
  map_smul (Ideal.Quotient.mkₐ ℂ (rel f)) c p

theorem Tracks.scale {A : Type} [CommRing A] [Algebra ℂ A] {p s : ι → A}
    {w e : ι → ι → A} {z : Co p} (h : Tracks p s w e z) (c : ℂ) :
    Tracks p s w (c • e) (c • z) := by
  simpa only [algebraMap_smul] using h.smul (algebraMap ℂ A c)

namespace Stage
variable [Fintype κ]

theorem Writes.sum {p : κ → S N} {w : κ → ι → S N} {d : κ → ι → ι → S N}
    (h : ∀ x, L.Writes b a l (p x) (w x) (d x)) (c : κ → ℂ) :
    L.Writes b a l (∑ x, c x • p x) (∑ x, c x • w x) (∑ x, c x • d x) := by
  constructor
  · intro i
    simp only [Finset.sum_apply,Pi.smul_apply,Finset.sum_mul,map_sum,smul_mul_assoc,red_smul]
    exact Finset.sum_congr rfl fun x _ => congrArg (c x • ·) ((h x).initial i)
  · intro i j
    simp only [Finset.sum_apply,Pi.smul_apply,Finset.mul_sum,mul_smul_comm,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← smul_sub,(h x).error]

theorem Recorded.sum {d : κ → ι → ι → S N} {z : κ → Ob (D.axis b)}
    (h : ∀ x, L.Recorded b (d x) (z x)) (c : κ → ℂ) :
    L.Recorded b (∑ x, c x • d x) (∑ x, c x • z x) := by
  unfold Recorded at h ⊢
  have H := Tracks.sum Finset.univ _ _ (fun x => (h x).scale (c x))
  have he : (fun i j => red F.form ((∑ x, c x • d x) i j)) =
      ∑ x, c x • (fun i j => red F.form (d x i j)) := by
    funext i j
    simp only [Finset.sum_apply,Pi.smul_apply,map_sum,red_smul]
  rw [he,Submodule.coe_sum]
  exact H

end Stage
end NcCubic.Paper.Polar.Formal
