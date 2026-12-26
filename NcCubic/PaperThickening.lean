/- A-v66, Proposition pg-fermat-thickening. -/
module

public import NcCubic.PaperThickeningChart
public import NcCubic.PaperThickeningProj

@[expose] public noncomputable section
namespace NcCubic.Paper.FermatThickening
open MvPolynomial AlgebraicGeometry CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading)
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} (I : GradedIdeal k m) (J : Ideal (Central m)) (j : Fin m)

/-- Add the equation uⱼ = 1 in the center. -/
def sliceIdeal : Ideal (Central m) := J ⊔ Ideal.span {X j - 1}

abbrev Slice := Central m ⧸ sliceIdeal J j

abbrev ChartRing :=
  HomogeneousLocalization.Away (quotientGrading I) (coordinate I (.inr j))

/-- For a variable v this is the projective ratio v/uⱼ. -/
def dehom (p : Ambient k m) : ChartRing I j :=
  DegreeOneChart.dehom (quotientGrading I) (coordinate_degree I (.inr j))
    (Ideal.Quotient.mk I.toIdeal p)

variable (hI : I.toIdeal = squareIdeal k m ⊔ J.map (liftCenter k))

include hI in
theorem chart_ideal : I.toIdeal ⊔ Ideal.span {X (.inr j) - 1} =
    squareIdeal k m ⊔ (sliceIdeal J j).map (liftCenter k) := by
  rw [hI, sliceIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_sub, map_one,
    sup_assoc]
  simp [liftCenter]

/-- Explicit isomorphism from the actual degree-zero localization of the homogeneous
quotient to the transverse algebra over the corresponding central chart. -/
def chartSplit : ChartRing I j ≃+* Transverse (Slice J j) (Active k) :=
  (DegreeOneChart.quotientEquiv I.toIdeal (quotientGrading I)
    (t := X (.inr j)) (coordinate_degree I _)).trans
    ((Ideal.quotEquivOfEq (chart_ideal I J j hI)).trans (splitEquiv k _))

include hI in
theorem chartSplit_dehom (p : Ambient k m) :
    chartSplit I J j hI (dehom I j p) =
      Ideal.Quotient.mk _ (splitAt k (sliceIdeal J j) p) := by
  unfold chartSplit dehom
  rw [RingEquiv.trans_apply, DegreeOneChart.quotientEquiv_dehom, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk, splitEquiv_mk]

/-- A product description on the central affine cover. The ring equivalence
identifies the coordinate ratios, and every base change to a field has a local
Artin ring with the stated composition length as a module over itself. -/
def HasTransverseCharts : Prop :=
  (∀ x : scheme I, ∃ j, x ∈ centralChart I j) ∧
  ∀ j : Fin m,
    (∃ e : ChartRing I j ≃+* Transverse (Slice J j) (Active k),
      (∀ i : Active k, e (dehom I j (X (.inl i))) = Ideal.Quotient.mk _ (X i)) ∧
      (∀ t : Fin m, e (dehom I j (X (.inr t))) =
        Ideal.Quotient.mk _ (C (Ideal.Quotient.mk (sliceIdeal J j) (X t))))) ∧
    Nonempty ((centralChart I j).toScheme ≅
      Spec (CommRingCat.of (Transverse (Slice J j) (Active k)))) ∧
    Nonempty (Module.Basis (Fin (8 ^ k)) (Slice J j) (Transverse (Slice J j) (Active k))) ∧
    ∀ (K : Type) [Field K] [Algebra (Slice J j) K],
      Nonempty (K ⊗[Slice J j] Transverse (Slice J j) (Active k) ≃ₐ[K]
        Transverse K (Active k)) ∧
      IsLocalRing (Transverse K (Active k)) ∧
      Module.length (Transverse K (Active k)) (Transverse K (Active k)) = 8 ^ k

include hI in
theorem hasTransverseCharts : HasTransverseCharts I J := by
  refine ⟨central_cover I (by rw [hI]; exact le_sup_left), fun j => ?_⟩
  let e := chartSplit I J j hI
  refine ⟨⟨e, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    simp only [e, chartSplit_dehom, splitAt_active]
  · intro t
    simp only [e, chartSplit_dehom, splitAt_central]
  · exact ⟨Proj.basicOpenIsoSpec _ _ (coordinate_degree I _) Nat.one_pos ≪≫
      Scheme.Spec.mapIso e.symm.toCommRingCatIso.op⟩
  · exact ⟨(transverseBasis (Slice J j) (Active k)).reindex
      (Fintype.equivFinOfCardEq (bit_count k))⟩
  · intro K _ _
    exact ⟨⟨baseChange _ K _⟩, transverse_local K _, transverse_artin_length K k⟩

end NcCubic.Paper.FermatThickening

namespace NcCubic.Paper
open MvPolynomial FermatThickening
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The Fermat critical scheme and its intersection with X, including their
projective supports, the free transverse algebras of length 8^k, and m = 0. -/
def ThickeningStatement : Prop :=
  ∀ k m : ℕ, (∀ i : Active k, pderiv (.inl i) (fermat k m) = X (.inl i) ^ 2) ∧
    (delta k m).toIdeal = squareIdeal k m ∧
    (0 < m →
      Set.range (inclusion (delta k m)) = Set.range (inclusion (center k m)) ∧
      HasTransverseCharts (delta k m) ⊥) ∧
    (2 ≤ m →
      Set.range (inclusion (onX k m)) = Set.range (inclusion (centerOnX k m)) ∧
      HasTransverseCharts (onX k m) (Ideal.span {centralEquation m})) ∧
    (m = 0 → IsEmpty (scheme (delta k m)))

theorem thickening : ThickeningStatement := by
  intro k m
  refine ⟨fermat_active k m, delta_ideal k m, fun _ => ⟨support_delta k m, ?_⟩,
    fun _ => ⟨support_onX k m, ?_⟩, ?_⟩
  · exact hasTransverseCharts _ _ (by rw [delta_ideal, Ideal.map_bot, sup_bot_eq])
  · exact hasTransverseCharts _ _ (onX_ideal k m)
  · rintro rfl
    exact empty_delta k

end NcCubic.Paper
