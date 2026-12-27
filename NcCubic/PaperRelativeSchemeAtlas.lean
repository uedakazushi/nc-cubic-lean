/- Components of the actual orbit space of the smooth presentation. -/
module
public import NcCubic.PaperRelativeSchemeFibres
public import NcCubic.PaperRelativeSchemeZero

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit StackQuotient Relative
variable {N : ℕ} [NeZero N] (hN : 0 < N)

abbrev PairOrbit (hN : 0 < N) := Orbit (pairPresentation hN)
def quotient (hN : 0 < N) : total N → PairOrbit hN :=
  proj (pairPresentation hN) ∘ (space hN).symm

theorem quotient_eq (x y : total N) :
    quotient hN x = quotient hN y ↔ ∃ z : (pairPresentation hN).arrows.left,
      (pairPresentation hN).source.left z = (space hN).symm x ∧
      (pairPresentation hN).target.left z = (space hN).symm y :=
  proj_eq (pairPresentation hN) _ _

theorem nonzero_quotient : quotient hN ⁻¹' (quotient hN '' nonzero N) = nonzero N := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y,hy,he⟩ hx
  obtain ⟨z,hz,hw⟩ := (quotient_eq hN x y).mp he.symm
  have hs : (pairPresentation hN).source.left z ∈ zero hN := by
    rw [hz]
    change (space hN ((space hN).symm x)).val ∈ Relative.zeroLocus N
    rw [Homeomorph.apply_symm_apply]
    exact hx
  have ht := zero_arrows hN z hs
  rw [hw] at ht
  change (space hN ((space hN).symm y)).val ∈ Relative.zeroLocus N at ht
  rw [Homeomorph.apply_symm_apply] at ht
  exact hy ht

theorem atlas : Atlas (quotient hN) where
  continuous := (continuous_proj _).comp (space hN).symm.continuous
  openMap := (open_proj _ (source_smooth hN (pairAction hN))).comp (space hN).symm.isOpenMap
  surjective := (surjective_proj _).comp (space hN).symm.surjective
  fibres y := by
    have h := orbit_fibres (pairPresentation hN) (source_smooth hN (pairAction hN))
      (source_geometric (pairAction hN)) y
    have he : quotient hN ⁻¹' {y} = space hN '' (proj (pairPresentation hN) ⁻¹' {y}) := by
      rw [Homeomorph.image_eq_preimage_symm]
      rfl
    rw [he]
    exact h.image _ (space hN).continuous.continuousOn
  zero := nonzero_quotient hN

def classify (h : 3 ≤ N) : Index N ≃ irreducibleComponents (PairOrbit hN) :=
  (atlas hN).classify h
def punctured (h : 3 ≤ N) :
    Index N ≃ irreducibleComponents (quotient hN '' nonzero N) :=
  (atlas hN).classify_nonzero h

theorem component_count (h : 3 ≤ N) : Nat.card (irreducibleComponents (PairOrbit hN)) = N/3 :=
  (atlas hN).count_all h

theorem punctured_count (h : 3 ≤ N) :
    Nat.card (irreducibleComponents (quotient hN '' nonzero N)) = N/3 :=
  (atlas hN).count_nonzero h

end NcCubic.Paper.RelativeScheme
