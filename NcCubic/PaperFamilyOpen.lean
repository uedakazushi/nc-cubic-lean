/- The singular locus is the projection of the projective incidence
scheme of common zeros of the partials. Properness gives openness of
the smooth locus over any commutative base. -/
module
public import NcCubic.PaperFamilyCondition
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjToSpecZero
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial AlgebraicGeometry Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {A : Type*} [CommRing A]

def project (x : ProjectiveSpectrum (polyGrading A n)) : PrimeSpectrum A :=
  PrimeSpectrum.comap C (_root_.Proj.toSpec (polyGrading A n) x)

theorem project_closed : IsClosedMap (project (A := A) (n := n)) := by
  let 𝒜 := polyGrading A n
  have : IsScalarTower A (𝒜 0) (Form (n+1) A) :=
    ⟨fun a x y => by
      change ((a • x : 𝒜 0) : Form (n+1) A) * y = _
      rw [Submodule.coe_smul]
      exact smul_mul_assoc a _ y⟩
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n+1)) A) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  let e := (Stacks.ProjectiveChart.degreeZeroEquiv A n).symm
  have he := PrimeSpectrum.isHomeomorph_comap_of_bijective (f := e.toRingHom) e.bijective
  have h : project = (PrimeSpectrum.comap e.toRingHom) ∘ (AlgebraicGeometry.Proj.toSpecZero 𝒜) := by
    funext x
    exact congrArg (PrimeSpectrum.comap e.toRingHom)
      (Stacks.AlgebraicGeometry.ProjToSpecZero.toSpecZero_apply 𝒜 x).symm
  rw [h]
  exact he.isClosedMap.comp (Scheme.Hom.isClosedMap _)

theorem bad_projection {F : Form (n+1) A} (hF : F.IsHomogeneous 3) :
    (smoothLocus F)ᶜ = project '' ProjectiveSpectrum.zeroLocus (polyGrading A n)
      (gradientIdeal F : Set (Form (n+1) A)) := by
  ext x
  constructor
  · intro hx
    change ¬ (∀ P : PrimeSpectrum (Form (n+1) A), PrimeSpectrum.comap C P = x →
        gradientIdeal F ≤ P.asIdeal → ∀ i, X i ∈ P.asIdeal) at hx
    push Not at hx
    obtain ⟨P,he,hp,i,hi⟩ := hx
    let 𝒜 := polyGrading A n
    have hn : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ P.asIdeal.homogeneousCore 𝒜 := by
      intro hl
      apply hi
      apply Ideal.toIdeal_homogeneousCore_le 𝒜
      exact hl (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Nat.zero_lt_one) (X_mem_one A n i))
    refine ⟨⟨_,P.isPrime.homogeneousCore,hn⟩,?_,?_⟩
    · change gradientIdeal F ≤ (P.asIdeal.homogeneousCore 𝒜).toIdeal
      rw [gradient_le_iff]
      intro j
      exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
        ⟨2,(mem_homogeneousSubmodule _ _).mpr hF.pderiv⟩ ((gradient_le_iff F _).mp hp j)
    · rw [← he]
      ext a
      change C a ∈ (P.asIdeal.homogeneousCore 𝒜).toIdeal ↔ C a ∈ P.asIdeal
      exact ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ _ h,
        Ideal.mem_homogeneousCore_of_homogeneous_of_mem
          ⟨0,(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C _ _)⟩⟩
  · rintro ⟨p,hp,rfl⟩ hx
    have h := hx (_root_.Proj.toSpec (polyGrading A n) p) rfl hp
    apply p.not_irrelevant_le
    exact (irrelevant_le_span_X A n).trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))

theorem smoothLocus_open {F : Form (n+1) A} (hF : F.IsHomogeneous 3) :
    IsOpen (smoothLocus F) := by
  rw [← isClosed_compl_iff,bad_projection hF]
  exact project_closed _ (ProjectiveSpectrum.isClosed_zeroLocus _ _)

end NcCubic.Paper.Family
