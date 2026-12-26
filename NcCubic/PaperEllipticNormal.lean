/- In a six-variable slice, a singular prime contains the height-four
prime of one of the two cones, strictly because the slice misses the
origin. The local dimension formula gives codimension at least two. -/
module

public import NcCubic.PaperEllipticRank
public import NcCubic.PaperEllipticLocalCM
public import StacksFrontier.RingTheory.Serre.Criterion
public import StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular
public import StacksFrontier.FieldTheory.Separable.PerfectField
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry ResidualZero
open Join (slot)
open Stacks.HomogeneousIdeal (quotientGrading)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : FixedSmooth g) (a : Coord) (q : Ideal (S ⧸ ideal hg a)) [q.IsPrime]

omit [q.IsPrime] in
theorem term_mem (s : Fin 2) : term g s ∈ primeOver hg a q :=
  slice_zero hg a q ((show (divisor hg).toIdeal ≤ ideal hg a from le_sup_left)
    (Ideal.subset_span (Set.mem_range_self s)))

theorem singular_height (hn : ¬Algebra.IsSmoothAt ℂ q) : 2 ≤ q.height := by
  rw [smooth_iff] at hn
  push Not at hn
  obtain ⟨s,hs⟩ := hn
  let U := (Finset.univ : Finset (Fin 2)).erase s
  let c := Join.independent U 0 (curves hg)
  let P := (c.ideal Finset.univ).toIdeal
  have hp : P.IsPrime := c.prime_cone _
  have he : P ≤ primeOver hg a q := by
    change Join.cone (p := Join.equation U 0 g) Finset.univ ≤ _
    rw [Join.cone_eq]
    refine (Ideal.radical_mono ?_).trans (Ideal.IsPrime.radical inferInstance).le
    rw [Ideal.span_le]
    rintro _ ⟨(t | ⟨t,i⟩ | j),_,rfl⟩
    · exact term_mem hg a q t
    · have ht : t.val = s := by simpa [U] using Finset.mem_compl.mp t.property
      rw [Join.equation,ht]
      exact hs i
    · exact Fin.elim0 j
  have hlt : P < primeOver hg a q := by
    apply lt_of_le_not_ge he
    intro h
    apply c.vertex Finset.univ a
    apply h
    exact slice_zero hg a q (le_sup_right (a := (divisor hg).toIdeal)
      (Ideal.mem_span_singleton_self (X a - 1)))
  have ht : P.height = 4 := by
    exact (c.height Finset.univ).trans (by simp [Join.Constraints,U])
  have hd := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hq := (slice_local (divisor_ci hg) a q).2
  change q.height + ↑(3 : ℕ) = (primeOver hg a q).height at hq
  rw [ht,← hq] at hd
  by_contra! h
  have hu : q.height + ↑(3 : ℕ) < (2 : ℕ∞) + ↑(3 : ℕ) :=
    (ENat.add_lt_add_iff_right (by simp)).mpr h
  exact (not_lt_of_ge hd) (hu.trans_eq (by norm_num))

theorem chart_normal : IsNormalRing (S ⧸ ideal hg a) := by
  apply Stacks.Serre.NormalityCriterion.solution.mpr
  constructor
  · intro p hp h
    have : Algebra.IsSeparableExtension ℂ p.ResidueField :=
      Algebra.isSeparableExtension_of_perfectField _ _
    apply (Algebra.isSmoothAt_iff_isRegularLocalRing (k := ℂ) p _).mp
    by_contra hn
    exact not_le_of_gt (show (1 : ℕ∞) < 2 by decide) ((singular_height hg a p hn).trans h)
  · intro p hp
    have hc := (slice_local (divisor_ci hg) a p).1
    rw [Module.IsMaximalCohenMacaulay] at hc
    rw [hc]
    exact min_le_right _ _

theorem normal : IsNormal (CriticalCover.locus (divisor hg)) := by
  let I := divisor hg
  let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan (quotientGrading I)
    (Join.coordinate I) (m := fun _ => 1) (Join.degree I) (fun _ => Nat.one_pos) (spans I)
  apply isNormal_of_openCover 𝒰.openCover
  intro i
  exact isNormal_spec_of_isNormalRing (IsNormalRing.congr (chartEquiv I i).symm (chart_normal hg i))

end NcCubic.Paper.Split
