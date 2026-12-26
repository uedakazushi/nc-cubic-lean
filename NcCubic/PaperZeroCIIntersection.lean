/- The residual complete intersection and its numerical invariants. -/
module

public import NcCubic.PaperZeroCIRegular
public import NcCubic.PaperZeroCIIdeal
public import NcCubic.PaperZeroCIProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CriticalCover TopologicalSpace
open BlockRank (Potentials Poly)
open PlaneGradient (total total_homogeneous)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

theorem z_empty (hm : m = 1) (hs : Degeneracy.Isolated (total f)) :
    IsEmpty (locus (zIdeal h)) := by
  subst m
  constructor
  intro x
  let y := embedding (zIdeal h) x
  have he := (mem_locus (zIdeal h) y).mp ⟨x,rfl⟩
  rw [zIdeal_eq,sup_le_iff,Ideal.span_singleton_le_iff_mem] at he
  let φ := DegeneracySupport.residue y
  let _ := y.isPrime
  have hg (i : Fin k × Fin 3) : φ (pderiv (.inl i) (total f)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (he.1 (Ideal.subset_span ⟨i,rfl⟩))
  have hF : φ (total f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he.2
  have hu : φ (X (.inr 0)) ≠ 0 := by
    intro hu
    have hz : DegeneracySupport.CenterZero (Degeneracy.coords φ) := by
      intro j
      rw [Subsingleton.elim j 0]
      exact hu
    exact DegeneracySupport.not_all_zero y hz fun t =>
      DegeneracySupport.off_of_critical h φ hz t fun i => hg (t,i)
  have hv := Degeneracy.differential_euler φ (total_homogeneous f h.1)
  rw [Degeneracy.differential_apply,Fintype.sum_sum_type] at hv
  simp only [hg,mul_zero,Finset.sum_const_zero,zero_add,Fin.sum_univ_one,
    Degeneracy.coords,hF,smul_zero] at hv
  apply hu
  apply vertex (total_homogeneous f h.1) hs φ
  rintro (i | j)
  · exact hg i
  · rw [Subsingleton.elim j 0]
    exact (mul_eq_zero.mp hv).resolve_left hu

def zType (k : ℕ) := quadraticType k ++ [3]

theorem z_ci (hm : 0 < m) (hs : Degeneracy.Isolated (total f)) :
    CompleteIntersection (zIdeal h) (zType k) := by
  obtain ⟨fs,hds,hh,hi,hr⟩ := delta_ci h
  refine ⟨fs ++ [(total f,3)], ?_, ?_, ?_, ?_⟩
  · simp [zType,hds]
  · intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    obtain ha | rfl := ha
    · exact hh a ha
    · exact ⟨show 0 < 3 by decide,total_homogeneous f h.1⟩
  · rw [List.map_append,List.map_singleton,Ideal.ofList_append,Ideal.ofList_singleton,hi,
      zIdeal_eq]
  · rw [List.map_append, List.map_singleton]
    constructor
    · rw [weak_append,hi]
      exact ⟨hr.toIsWeaklyRegular, regular h hm hs⟩
    · rw [smul_eq_mul,Ideal.mul_top,Ideal.ofList_append,Ideal.ofList_singleton,hi]
      exact Ne.symm ((zIdeal_eq h) ▸ zProper h)

def Numerical : Prop :=
  CompleteIntersection (zIdeal h) (zType k) ∧
  Nonempty (locus (zIdeal h)) ∧
  topologicalKrullDim (locus (zIdeal h)) = ((m-2 : ℕ) : WithBot ℕ∞) ∧
  HasDegree (zIdeal h).toIdeal (m-2) (3*8^k) ∧
  DualizingTwist (zIdeal h) (zType k) (3*(k : ℤ)+3-m)

theorem numerical (hm : 2 ≤ m) (hs : Degeneracy.Isolated (total f)) : Numerical h := by
  have hc := z_ci h (by omega) hs
  have hd : Fintype.card (BlockIndex k m) = (zType k).length + (m-2) + 1 := by
    rw [card_ambient]
    simp only [zType,quadraticType,List.length_append,List.length_singleton,List.length_replicate]
    omega
  refine ⟨hc,ci_nonempty hc (by omega),ci_dim hc hd,?_,?_⟩
  · have hg := hc.degree hd
    rw [zType,quadraticType,List.prod_append,List.prod_replicate,List.prod_singleton,pow_mul,
      mul_comm _ 3] at hg
    exact hg
  · have hu := hc.dualizing
    rw [zType,quadraticType,List.sum_append,List.sum_replicate,List.sum_singleton,
      smul_eq_mul,card_ambient] at hu
    have he : ((3*k*2+3 : ℕ) : ℤ) - ((3*k+m : ℕ) : ℤ) = 3*(k : ℤ)+3-m := by
      push_cast
      ring
    rw [he] at hu
    exact hu

end NcCubic.Paper.ResidualZero
