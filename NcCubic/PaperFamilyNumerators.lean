/- Homogeneous representatives for arbitrary chart sections, with one
degree and one common denominator exponent on the whole cover. -/
module
public import NcCubic.PaperFamilyChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A]

def homogenizeAt (i : Fin N) (e : ℕ) (p : Form N A) :=
  ∑ n ∈ Finset.range (p.totalDegree+1), X i ^ (e-n) * homogeneousComponent n p

theorem homogenizeAt_degree (i : Fin N) (e : ℕ) (p : Form N A) (h : p.totalDegree ≤ e) :
    (homogenizeAt i e p).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have ht := ((isHomogeneous_X A i).pow (e-n)).mul (homogeneousComponent_isHomogeneous n p)
  rwa [one_mul,Nat.sub_add_cancel (by omega)] at ht

namespace Equation
variable (F : Equation N A)

theorem chart_homogenizeAt (i : Fin N) (e : ℕ) (p : Form N A) :
    F.chart i (homogenizeAt i e p) = F.chart i p := by
  simp only [homogenizeAt,map_sum,map_mul,map_pow,F.chart_self,one_pow,one_mul
    ]
  rw [← map_sum,sum_homogeneousComponent]

theorem chart_numerators (s : ∀ i, F.Chart i) (d : ℕ) :
    ∃ (m : ℕ) (f : Fin N → Form N A),
      (∀ i, (f i).IsHomogeneous (m+d)) ∧ ∀ i, F.chart i (f i) = s i := by
  choose p hp using fun i => F.chart_surjective i (s i)
  let m := Finset.univ.sup fun i => (p i).totalDegree
  refine ⟨m,fun i => homogenizeAt i (m+d) (p i),fun i => ?_,fun i => ?_⟩
  · have hi : (p i).totalDegree ≤ m := Finset.le_sup (f := fun j => (p j).totalDegree)
      (Finset.mem_univ i)
    exact homogenizeAt_degree _ _ _ (by omega)
  · rw [F.chart_homogenizeAt,hp]

end Equation
end NcCubic.Paper.Family
