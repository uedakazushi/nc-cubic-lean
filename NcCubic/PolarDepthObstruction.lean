/- Solving the scalar 1-cocycle coordinatewise gives a defect in
the wedge cokernel. All such defects lie in a single vector space
of finite dimension independent of the order of approximation. -/
module
public import NcCubic.PolarDepthRecords
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial
variable {A ι : Type} [CommRing A] [IsNoetherianRing A]
set_option maxHeartbeats 550000

theorem tracks_exists {J : Ideal A} {p s : ι → A} {w e : ι → ι → A}
    (hs : J ≤ (Ideal.span (Set.range s)).radical) (hd : 3 ≤ Module.depth A J A)
    (hw : ∀ i, Parallel p (w i))
    (he : ∀ i j k a, s i * (w j a * e j k) =
      s j * (w i a * e i k) - s k * (w i a * e i j)) :
    ∃ z : Co p, Tracks p s w e z := by
  choose b hb using fun a => Koszul.one hs hd (fun i j => w i a * e i j) (fun i j k => he i j k a)
  let u (i : ι) := fun a => b a i
  have h (i j a : ι) : w i a * e i j = s i * u j a - s j * u i a := hb a i j
  have hz (a c i j : ι) :
      s i • wedge p (u j) a c = s j • wedge p (u i) a c := by
    change s i * (p a * u j c - p c * u j a) = s j * (p a * u i c - p c * u i a)
    linear_combination e i j * hw i a c - p a * h i j c + p c * h i j a
  have hd' : 2 ≤ Module.depth A J A := (show (2 : ℕ∞) ≤ 3 by decide).trans hd
  choose v hv using fun a c => Koszul.zero hs hd' (fun i => wedge p (u i) a c) (hz a c)
  exact ⟨_,u,v,h,fun i => funext fun a => funext fun c => hv a c i,rfl⟩

variable {N : ℕ} {f : S N}

abbrev coords (f : S N) := fun i : Fin N => red f (X i)
abbrev Ob (p : ι → R f) := supported (coords f) (Co p)

theorem finite_ob [Fintype ι] (p : ι → R f) : Module.Finite ℂ (Ob p) := by
  apply finite_supported (f := f) (V := Co p) (t := X)
  rw [Covers,point,origin,Ideal.map_span,← Set.range_comp]
  exact Ideal.le_radical

theorem obstruct {p : ι → R f} {t : ι → S N} {w e : ι → ι → R f}
    (hs : Covers f t) (hd : 3 ≤ Module.depth (R f) (point f) (R f))
    (hw : ∀ i, Parallel p (w i))
    (he : ∀ i j k a, red f (t i) * (w j a * e j k) =
      red f (t j) * (w i a * e i k) - red f (t k) * (w i a * e i j)) :
    ∃ z : Ob p, Tracks p (fun i => red f (t i)) w e z.val := by
  obtain ⟨z,hz⟩ := tracks_exists hs hd hw he
  exact ⟨⟨z,hz.supported fun i => hs (Ideal.mem_map_of_mem _
    (Ideal.subset_span (Set.mem_range_self i)))⟩,hz⟩

end NcCubic.Paper.Polar.Formal
