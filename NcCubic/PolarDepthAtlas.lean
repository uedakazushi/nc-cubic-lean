/- Rational frames indexed by the principal opens of the diagonal
entries of a rank-one matrix. All transition denominators are given
the same degree. -/
module
public import NcCubic.PolarDepthHomogeneous
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family LinearAction
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {F : Equation N ℂ} {ι : Type} {k : ℕ}

theorem Covers.power {f : S N} {s : ι → S N} (h : Covers f s) (n : ℕ) :
    Covers f (fun i => s i ^ n) := by
  simpa only [pow_one] using h.layers 1 n

theorem point_le (F : Equation N ℂ) : point F.form ≤ vertex F := by
  erw [point,Ideal.map_le_iff_le_comap,origin,Ideal.span_le,Set.range_subset_iff]
  intro i
  exact (vertex_mem F (X i)).mpr (by simp)

structure Atlas (F : Equation N ℂ) (ι : Type) where
  ge : 5 ≤ N
  d : ℕ
  pos : 0 < d
  A : ι → ι → S N
  hom : ∀ i j, (A i j).IsHomogeneous d
  rank : RankOne (fun i j => red F.form (A i j))
  base : Covers F.form (fun i => A i i)

namespace Atlas
variable (D : Atlas F ι)

abbrev t (i : ι) := D.A i i

theorem rank_three (i j l : ι) :
    red F.form (D.A i j) * red F.form (D.A j l) =
      red F.form (D.A i l) * red F.form (D.t j) :=
  D.rank i j j l

include D

theorem nonzero : F.form ≠ 0 := (cubic_prime F (by have := D.ge; omega)).ne_zero

theorem depth_power (hk : 0 < k) :
    4 ≤ Module.depth (R (F.form^k)) (point (F.form^k)) (R (F.form^k)) := by
  apply depth D.ge (pow_ne_zero k D.nonzero)
  exact (origin N).pow_mem_of_mem
    (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule
      (by decide : 0 < 3) F.homogeneous) k hk

theorem depth_base : 4 ≤ Module.depth (R F.form) (point F.form) (R F.form) := by
  have h := D.depth_power (show 0 < 1 by decide)
  erw [pow_one] at h
  exact h

theorem integral : IsDomain (R F.form) := domain F (by have := D.ge; omega)

end Atlas

structure Stage (D : Atlas F ι) (k : ℕ) where
  E : ℕ
  large : 3*k ≤ E
  above : D.d ≤ E
  s : ι → S N
  u : ι → S N
  hs : ∀ i, (s i).IsHomogeneous E
  hu : ∀ i, (u i).IsHomogeneous (E-D.d)
  rel : ∀ i, s i = u i * D.t i
  cover : Covers F.form s
  g : ι → ι → S N
  hg : ∀ i j, (g i j).IsHomogeneous (2*E)
  initial : ∀ i j, red F.form (g i j) = red F.form (s i * u j * D.A i j)
  transition : ∀ i j l, red (F.form^k) (g i j * g j l) =
    red (F.form^k) (s j ^ 2 * g i l)

namespace Stage
variable {D : Atlas F ι}

def first (D : Atlas F ι) : Stage D 1 where
  E := D.d * 3
  large := by have := D.pos; omega
  above := by omega
  s i := D.t i ^ 3
  u i := D.t i ^ 2
  hs i := (D.hom i i).pow 3
  hu i := by rw [show D.d*3-D.d = D.d*2 by omega]; exact (D.hom i i).pow 2
  rel i := pow_succ _ 2
  cover := D.base.power 3
  g i j := D.t i^3 * D.t j^2 * D.A i j
  hg i j := by
    rw [show 2*(D.d*3) = D.d*3 + D.d*2 + D.d by omega]
    exact (((D.hom i i).pow 3).mul ((D.hom j j).pow 2)).mul (D.hom i j)
  initial _ _ := rfl
  transition i j l := by
    erw [pow_one]
    simp only [map_mul,map_pow]
    linear_combination red F.form (D.t i)^3 * red F.form (D.t j)^5 *
      red F.form (D.t l)^2 * D.rank_three i j l

variable (L : Stage D k)

theorem mod_transition (hk : 0 < k) (i j l : ι) :
    red F.form (L.g i j) * red F.form (L.g j l) =
      red F.form (L.s j) ^ 2 * red F.form (L.g i l) := by
  simpa only [map_mul,map_pow] using reduce hk (L.transition i j l)

theorem mod_diagonal (i : ι) : red F.form (L.g i i) = red F.form (L.s i) ^ 2 := by
  rw [L.initial,mul_assoc,← L.rel,map_mul,sq]

end Stage
end NcCubic.Paper.Polar.Formal
