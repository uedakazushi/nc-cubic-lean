/- Take graded pieces without leaving the line determined by the chart.
An ordinary local generator then yields one homogeneous system of
coordinates, everywhere defined on the projective hypersurface. -/
module
public import NcCubic.PolarClear
public import NcCubic.PolarCover
public import NcCubic.Geometry.HomogeneousDivision

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial LinearAction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section
variable {N : ℕ} (F : Equation N ℂ)

abbrev part (q : Tuple N) (d : ℕ) : Tuple N := fun i => homogeneousComponent d (q i)
abbrev degrees (q : Tuple N) := Finset.range (Finset.univ.sup (fun i => (q i).totalDegree) + 1)

theorem part_homogeneous (q : Tuple N) (d : ℕ) (i : Fin N) : (part q d i).IsHomogeneous d :=
  (mem_homogeneousSubmodule d _).mp (homogeneousComponent_mem _ _)

theorem parallel_part {p q : Tuple N} {e : ℕ} (hp : ∀ i, (p i).IsHomogeneous e)
    (h : Parallel (reduce F p) (reduce F q)) (d : ℕ) :
    Parallel (reduce F p) (reduce F (part q d)) := by
  intro i j
  have hm : p i * q j - p j * q i ∈ F.coneIdeal.toIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,map_mul,mul_comm _ (Q F (q i))]
    exact sub_eq_zero.mpr (h i j)
  have hc := homogeneousComponent_mem_of_mem F.coneIdeal.isHomogeneous hm (e+d)
  rw [map_sub,homogeneousComponent_mul_homogeneous_left _ (hp i),
    homogeneousComponent_mul_homogeneous_left _ (hp j)] at hc
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr hc
  rw [map_sub,map_mul,map_mul,sub_eq_zero,mul_comm _ (Q F (homogeneousComponent d (q i)))] at he
  exact he

theorem sum_part (q : Tuple N) (i : Fin N) :
    ∑ d ∈ degrees q, part q d i = q i := by
  refine Eq.trans (Finset.sum_subset (s₁ := Finset.range ((q i).totalDegree+1))
    (Finset.range_mono (Nat.add_le_add_right
      (Finset.le_sup (f := fun j => (q j).totalDegree) (Finset.mem_univ i)) 1)) ?_).symm
    (sum_homogeneousComponent (q i))
  intro d _ hd
  exact homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hd; omega)

theorem sum_germ (q : Tuple N) : ∑ d ∈ degrees q, germ F (part q d) = germ F q := by
  funext i
  rw [Finset.sum_apply]
  change (∑ d ∈ degrees q, localForm F (part q d i)) = localForm F (q i)
  rw [← map_sum,sum_part]

end

variable {n : ℕ} {F : Equation (n+1) ℂ} {φ : Aut (over F)} {p : Tuple (n+1)}

theorem Chart.globalize (hp : Chart F φ p) (hN : 3 ≤ n+1)
    (hd : (2 : ℕ∞) ≤ Module.depth (Local F) (m F) (Local F))
    {v : Fin (n+1) → Local F} (hv : FreeAway (m F) v) (h : Parallel (germ F p) v) :
    ∃ (d : ℕ) (q : Tuple (n+1)), (∀ i, (q i).IsHomogeneous d) ∧ Everywhere F q ∧
      Describes F φ q := by
  have := domain F hN
  obtain ⟨q,hq,hpq⟩ := clear_free F hv h
  obtain ⟨e,_,he⟩ := hp.homogeneous
  have hpiece (d : ℕ) := parallel_part F he hpq d
  obtain ⟨d,hdq⟩ := select_part (degrees q) (fun d => germ F (part q d))
    hd (hp.germ_ne hN) hq (hpq.map (B := Local F) (loc F)) (fun d => (hpiece d).map (B := Local F) (loc F)) (sum_germ F q)
  exact ⟨d,part q d,part_homogeneous q d,
    everywhere_of_germ F (part_homogeneous q d) hdq,hp.describes hN (hpiece d)⟩

end NcCubic.Paper.Polar
