/- Dimension and integrality of cones. The argument with stalks for
integrality adapts StacksFrontier/AlgebraicGeometry/Curves/PlaneCurveIrreducibleEquation.lean
(isIntegral_proj_of_isDomain, Apache-2.0) to an explicit nonzero homogeneous coordinate. -/
module
public import NcCubic.JoinHeight
public import NcCubic.PaperThickeningChart
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain
public import StacksFrontier.Topology.Dimension.Krull
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.gradedAlgebra

theorem slice_dimension {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {n : ℕ} (hd : ringKrullDim A = ↑(n+1))
    (r : A) (hr : r ≠ 0) (p : PrimeSpectrum (A ⧸ Ideal.span {r})) :
    ringKrullDim (A ⧸ Ideal.span {r}) = n := by
  have hp : Ideal.span {r} ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp p.nontrivial
  obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal _ hp
  have he := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim ℂ A).1 q
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have hs := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr) (p := q) he.symm (hl (Ideal.mem_span_singleton_self r))
  apply eq_nat_of_add_eq (m := 1)
  simpa only [Nat.cast_one] using hs.trans hd

variable {σ : Type} (I : GrIdeal σ)

abbrev scheme : Scheme := Proj (quotientGrading I)
abbrev coordinate (a : σ) := Ideal.Quotient.mk I.toIdeal (X a)
theorem degree (a : σ) : coordinate I a ∈ quotientGrading I 1 :=
  GradedRingHom.map_mem (quotientMk I) ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _))
abbrev chart (a : σ) := Proj.basicOpen (quotientGrading I) (coordinate I a)

def inclusion : scheme I ⟶ Proj (homogeneousSubmodule σ ℂ) :=
  Proj.map (quotientMk I) (Proj.irrelevant_le_map_of_surjective _
    (Stacks.HomogeneousIdeal.surjective_quotientMk _))

instance : IsClosedImmersion (inclusion I) := Proj.isClosedImmersion_map_quotientMk _

theorem image_iff (x : AlgebraicGeometry.Proj (homogeneousSubmodule σ ℂ)) :
    x ∈ Set.range (inclusion I) ↔ I.toIdeal ≤ x.asHomogeneousIdeal.toIdeal :=
  ProjectiveSpectrum.Proj.mem_range_map_quotientMk_iff _ I x

theorem cover (x : scheme I) : ∃ a, x ∈ chart I a := by
  by_contra! hn
  let p := inclusion I x
  have hx : Ideal.span (Set.range X) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro a
    by_contra ha
    exact hn a ((Proj.mem_basicOpen _ _ _).mpr ha)
  apply p.not_irrelevant_le
  exact ((HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hd _ hf =>
    hx (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hf))

variable [Finite σ] [I.toIdeal.IsPrime]

omit [Finite σ] in
theorem integral_of_relevant (a : σ) (ha : X a ∉ I.toIdeal) : IsIntegral (scheme I) := by
  let 𝒜 := quotientGrading I
  let p : ProjectiveSpectrum 𝒜 := ⟨⊥, by
    simpa using (inferInstance : (⊥ : Ideal (MvPolynomial σ ℂ ⧸ I.toIdeal)).IsPrime), by
    intro h
    have hz : coordinate I a ∈ (⊥ : HomogeneousIdeal 𝒜) :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (degree I a))
    exact ha (Ideal.Quotient.eq_zero_iff_mem.mp (show coordinate I a = 0 from hz))⟩
  have hp : closure ({p} : Set (ProjectiveSpectrum 𝒜)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (ProjectiveSpectrum.le_iff_mem_closure 𝒜 p x).mp
      (show p.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  have : IrreducibleSpace (scheme I) :=
    (irreducibleSpace_def _).mpr (by
      change IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
      rw [← hp]
      exact isIrreducible_singleton.closure)
  have hstalk (x : scheme I) : _root_.IsReduced ((scheme I).presheaf.stalk x) := by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have : IsDomain (AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
      Function.Injective.isDomain
        (algebraMap (AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (HomogeneousLocalization.val_injective _)
    exact isReduced_of_injective (Proj.stalkIso' 𝒜 x) (Proj.stalkIso' 𝒜 x).injective
  have : IsReduced (scheme I) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _


theorem integral (hl : I.toIdeal.height < Nat.card σ) : IsIntegral (scheme I) := by
  obtain ⟨a,ha⟩ := relevant I.toIdeal hl
  exact integral_of_relevant I a ha

variable {n : ℕ} (hd : ringKrullDim (MvPolynomial σ ℂ ⧸ I.toIdeal) = ↑(n+1))
  (hv : ∀ a, X a - 1 ∉ I.toIdeal)

include hd hv in
theorem chart_dimension (a : σ) (x : scheme I) (hx : x ∈ chart I a) :
    topologicalKrullDim ((chart I a : Set (scheme I))) = n := by
  let e : (chart I a : Set (scheme I)) ≃ₜ PrimeSpectrum (Away (quotientGrading I) (coordinate I a)) :=
    (Proj.basicOpenIsoSpec (quotientGrading I) (coordinate I a) (degree I a) Nat.one_pos).hom.homeomorph
  let g := Paper.DegreeOneChart.chartEquiv (quotientGrading I) (degree I a)
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, g.ringKrullDim]
  have hne : coordinate I a - 1 ≠ 0 := by
    rw [coordinate, ← map_one (Ideal.Quotient.mk I.toIdeal), ← map_sub,
      Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hv a
  exact slice_dimension hd _ hne (PrimeSpectrum.comap g.symm.toRingHom (e ⟨x,hx⟩))

include hd hv in
theorem proj_dimension (hl : I.toIdeal.height < Nat.card σ) :
    topologicalKrullDim (scheme I) = n := by
  have := integral I hl
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_localKrullDim]
    refine iSup_le fun x => ?_
    obtain ⟨i,hi⟩ := cover I x
    refine le_trans ?_ (chart_dimension I hd hv i x hi).le
    exact iInf_le_of_le (chart I i : Set _) (iInf_le_of_le (chart I i).2 (iInf_le _ hi))
  · obtain ⟨x⟩ := (inferInstance : Nonempty (scheme I))
    obtain ⟨i,hi⟩ := cover I x
    exact (chart_dimension I hd hv i x hi).ge.trans
      (topologicalKrullDim_subspace_le (scheme I) (chart I i : Set _))

namespace Independent

variable {ι : Type} {p : ι → MvPolynomial σ ℂ} {B : ι → Set σ} (h : Independent p B)
  (S : Finset ι)

theorem projective (hn : Nat.card σ = (n+1) + S.card) :
    IsIntegral (scheme (h.ideal S)) ∧ topologicalKrullDim (scheme (h.ideal S)) = n := by
  have hl : (h.ideal S).toIdeal.height < Nat.card σ := by
    change (cone (p := p) S).height < _
    rw [h.height, hn]
    exact_mod_cast show S.card < n+1+S.card by omega
  exact ⟨integral _ hl, proj_dimension _ (h.dimension S hn) (h.vertex S) hl⟩

end Independent
end NcCubic.Join
