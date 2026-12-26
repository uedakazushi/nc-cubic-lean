/- Projective support and the central affine cover of the Fermat critical schemes. -/
module

public import NcCubic.PaperThickeningFermat
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

@[expose] public noncomputable section
namespace NcCubic.Paper.FermatThickening
open MvPolynomial AlgebraicGeometry CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} (I : GradedIdeal k m)

abbrev scheme : Scheme := Proj (quotientGrading I)

def inclusion : scheme I ⟶ Proj (homogeneousSubmodule (BlockIndex k m) ℂ) :=
  Proj.map (quotientMk I) (Proj.irrelevant_le_map_of_surjective _
    (Stacks.HomogeneousIdeal.surjective_quotientMk _))

instance : IsClosedImmersion (inclusion I) := Proj.isClosedImmersion_map_quotientMk _

theorem mem_image (x : AlgebraicGeometry.Proj (homogeneousSubmodule (BlockIndex k m) ℂ)) :
    x ∈ Set.range (inclusion I) ↔ I.toIdeal ≤ x.asHomogeneousIdeal.toIdeal :=
  ProjectiveSpectrum.Proj.mem_range_map_quotientMk_iff _ I x

theorem squareIdeal_le_iff (P : Ideal (Ambient k m)) (hp : P.IsPrime) :
    squareIdeal k m ≤ P ↔ centerIdeal k m ≤ P := by
  rw [squareIdeal, centerIdeal, Ideal.span_le, Ideal.span_le, Set.range_subset_iff,
    Set.range_subset_iff]
  exact ⟨fun h i => hp.mem_of_pow_mem 2 (h i), fun h i => Ideal.pow_mem_of_mem _ (h i) _ (by decide)⟩

theorem support_delta (k m : ℕ) :
    Set.range (inclusion (delta k m)) = Set.range (inclusion (center k m)) := by
  ext x
  rw [mem_image, mem_image, delta_ideal]
  exact squareIdeal_le_iff _ x.isPrime

theorem support_onX (k m : ℕ) :
    Set.range (inclusion (onX k m)) = Set.range (inclusion (centerOnX k m)) := by
  ext x
  rw [mem_image, mem_image, onX_ideal, Ideal.map_span, Set.image_singleton, sup_le_iff,
    squareIdeal_le_iff _ x.isPrime]
  exact sup_le_iff.symm

abbrev coordinate (i : BlockIndex k m) := Ideal.Quotient.mk I.toIdeal (X i)

theorem coordinate_degree (i : BlockIndex k m) :
    coordinate I i ∈ quotientGrading I 1 :=
  GradedRingHom.map_mem (quotientMk I)
    ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _))

abbrev centralChart (j : Fin m) := Proj.basicOpen (quotientGrading I) (coordinate I (.inr j))

/-- Active coordinates are nilpotent in the quotient. Hence the *central*
standard opens cover, even at non-closed points. -/
theorem central_cover (h : squareIdeal k m ≤ I.toIdeal) (x : scheme I) :
    ∃ j : Fin m, x ∈ centralChart I j := by
  by_contra! hn
  let p := inclusion I x
  have hp : I.toIdeal ≤ p.asHomogeneousIdeal.toIdeal := (mem_image I _).mp ⟨x,rfl⟩
  have hc : centerIdeal k m ≤ p.asHomogeneousIdeal.toIdeal :=
    (squareIdeal_le_iff _ p.isPrime).mp (h.trans hp)
  have hx : Ideal.span (Set.range X) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le, Set.range_subset_iff]
    rintro (i | j)
    · exact hc (Ideal.subset_span ⟨i,rfl⟩)
    · by_contra hj
      exact hn j ((Proj.mem_basicOpen _ _ _).mpr hj)
  apply p.not_irrelevant_le
  exact ((HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hd _ hf =>
    hx (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hf))

theorem empty_delta (k : ℕ) : IsEmpty (scheme (delta k 0)) := by
  constructor
  intro x
  obtain ⟨j,_⟩ := central_cover (delta k 0) (delta_ideal k 0).ge x
  exact Fin.elim0 j

end NcCubic.Paper.FermatThickening
