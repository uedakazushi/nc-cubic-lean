/- A-v66, Lemma pg-gradient. -/
module

public import NcCubic.CubicDifferential
public import NcCubic.Geometry.GradedKoszul
public import NcCubic.Geometry.CanonicalHypersurface
public import StacksFrontier.RingTheory.Sequence.Regular.Basic

@[expose] public section
noncomputable section
namespace NcCubic.Paper
open MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousSequence

variable {K σ : Type*} [Field K]

/-- A homogeneous element of a graded quotient survives localization at the
origin unless it was already zero. The component of the original degree is
the element multiplied by the nonzero constant coefficient of the denominator. -/
theorem mem_of_localized_mem {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {d : ℕ} {x : MvPolynomial σ K} (hx : x.IsHomogeneous d)
    (h : let m := vanishingIdeal K ({0} : Set (σ → K))
         let φ := algebraMap (MvPolynomial σ K) (Localization.AtPrime m)
         φ x ∈ I.map φ) : x ∈ I := by
  let m := vanishingIdeal K ({0} : Set (σ → K))
  obtain ⟨s, hs, hmul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    m.primeCompl (Localization.AtPrime m) I x).mp h
  have hs0 : s.coeff 0 ≠ 0 := by
    intro hzero
    apply hs
    apply (mem_vanishingIdeal_singleton_iff (0 : σ → K) s).mpr
    simpa [aeval_zero, constantCoeff] using hzero
  have hproj : homogeneousComponent (0 + d) (s * x) = homogeneousComponent 0 s * x := by
    rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
    exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule σ K) (i := 0) (a := s)
      ((mem_homogeneousSubmodule d x).mpr hx)
  have hmem := homogeneousComponent_mem_of_mem hI hmul (0 + d)
  rw [hproj, homogeneousComponent_zero] at hmem
  exact (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hs0).map C)).mp hmem

/-- For a homogeneous sequence, weak regularity at the origin gives weak
regularity over the full polynomial ring, one homogeneous coefficient at
a time. The terms need not all have the same degree. -/
theorem weaklyRegular_of_localized (rs : List (MvPolynomial σ K))
    (hrs : ∀ r ∈ rs, ∃ d, r.IsHomogeneous d)
    (h : let m := vanishingIdeal K ({0} : Set (σ → K))
         let S := Localization.AtPrime m
         IsWeaklyRegular S (rs.map (algebraMap (MvPolynomial σ K) S))) :
    IsWeaklyRegular (MvPolynomial σ K) rs := by
  let m := vanishingIdeal K ({0} : Set (σ → K))
  let S := Localization.AtPrime m
  let φ := algebraMap (MvPolynomial σ K) S
  rw [isWeaklyRegular_iff_forall_mul_mem]
  intro i hi y hy
  let I := Ideal.ofList (rs.take i)
  have hI : I.IsHomogeneous (homogeneousSubmodule σ K) := by
    apply Ideal.homogeneous_span
    intro r hr
    obtain ⟨d, hd⟩ := hrs r (List.mem_of_mem_take hr)
    exact ⟨d, (mem_homogeneousSubmodule d r).mpr hd⟩
  obtain ⟨d, hd⟩ := hrs _ (List.getElem_mem hi)
  apply (mem_iff_homogeneousComponent_mem hI y).mpr
  intro e
  have hproj : homogeneousComponent (d + e) (rs[i] * y) =
      rs[i] * homogeneousComponent e y := by
    rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
    exact DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule σ K) (j := e) (b := y)
      ((mem_homogeneousSubmodule d rs[i]).mpr hd)
  have hmem := homogeneousComponent_mem_of_mem hI hy (d + e)
  rw [hproj] at hmem
  apply mem_of_localized_mem hI (homogeneousComponent_isHomogeneous e y)
  have hstep := (isWeaklyRegular_iff_forall_mul_mem (rs.map φ)).mp h i
    (by simpa using hi) (φ (homogeneousComponent e y))
  rw [List.getElem_map, ← List.map_take, ← Ideal.map_ofList, ← map_mul] at hstep
  exact hstep (Ideal.mem_map_of_mem φ hmem)

/-- An isolated homogeneous intersection of N hypersurfaces in affine N-space
is a regular sequence globally in its prescribed order. -/
theorem regular_of_isolated [IsAlgClosed K] {N d : ℕ}
    (f : Fin N → MvPolynomial (Fin N) K) (hd : d ≠ 0)
    (hf : ∀ i, (f i).IsHomogeneous d)
    (hiso : ∀ x : Fin N → K, (∀ i, eval x (f i) = 0) → x = 0) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin N) K) (List.ofFn f) := by
  let m := vanishingIdeal K ({0} : Set (Fin N → K))
  have hm : Ideal.span (Set.range f) ≤ m := by
    rw [show m = _ from (GradientSyzygy.radical_span_eq_vanishingIdeal_zero f hd hf hiso).symm]
    exact Ideal.le_radical
  have hproper : Ideal.span (Set.range f) ≠ ⊤ :=
    ne_top_of_le_ne_top (Ideal.IsPrime.ne_top (inferInstance : m.IsPrime)) hm
  have hreg := GradientRegularity.polynomial_regular_at_containing_primes_of_dimension_zero
    f hproper (GradientSyzygy.quotient_dimension_zero f hd hf hiso) m hm
  refine ⟨weaklyRegular_of_localized _ ?_ hreg.toIsWeaklyRegular, ?_⟩
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨d, hf i⟩
  · have heq : Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
      congrArg Ideal.span (Set.ext fun _ => List.mem_ofFn)
    rw [smul_eq_mul, Ideal.mul_top, heq]
    exact Ne.symm hproper

end HomogeneousSequence

open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface

/-- Global regularity in S, exactness in all positive Koszul degrees, and
the absence of relations with coefficients of total degree at most one. -/
def GradientStatement : Prop :=
  ∀ (n : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    RingTheory.Sequence.IsRegular (CubicPolynomial (n+2)) (List.ofFn (fun i => pderiv i F)) ∧
    Koszul.IsKoszulRegular (fun i => pderiv i F) ∧
    (∀ a : Fin (n+2) → CubicPolynomial (n+2), (∀ i, (a i).totalDegree ≤ 1) →
      (∑ i, a i * pderiv i F) = 0 → a = 0)

theorem gradient : GradientStatement := by
  intro n F hF hne hs
  have hiso := (smooth_iff_isolated_gradient F hF hne).mp hs
  exact ⟨HomogeneousSequence.regular_of_isolated _ (by decide : 2 ≠ 0)
      (CubicDifferential.derivative_homogeneous hF) hiso,
    Geometry.GradedKoszul.gradient_koszulRegular F hF hiso,
    GradientRegularity.cubic_linear_syzygy_zero F hF hiso⟩

end NcCubic.Paper
