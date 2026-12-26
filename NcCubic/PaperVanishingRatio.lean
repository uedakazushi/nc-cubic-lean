/- Coordinates and overlaps of normalized charts, with the actual
restriction maps of the projective scheme. -/
module

public import NcCubic.PaperVanishingSections
public import StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.ChartBasicOpen

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Geometry.AffineSmoothness (coefficientMap)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} (Z : Variety r n) (a b : Idx r)

def res {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) :
    Γ(X,U) →+* Γ(X,V) := (X.presheaf.map (homOfLE h).op).hom

theorem res_coeff {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {U V : X.Opens}
    (h : V ≤ U) (c : ℂ) : res h (coefficientMap f U c) = coefficientMap f V c := by
  have he := f.appLE_map (U := ⊤) (show U ≤ f ⁻¹ᵁ ⊤ from le_top) (homOfLE h).op
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he)
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)

abbrev ratio (j : Idx r) := Z.sectionsMap a (X j)

theorem ratio_eq : Z.ratio a b =
    (Proj.awayToSection Z.grading (Z.coordinate a)).hom
      (Away.mk Z.grading (Join.degree Z.ideal a) 1 (Z.coordinate b)
        (by simpa using Join.degree Z.ideal b)) := by
  have he : ResidualZero.chartEquiv Z.ideal a
      (DegreeOneChart.dehom Z.grading (Join.degree Z.ideal a) (Z.coordinate b)) =
      Ideal.Quotient.mk (ResidualZero.slice Z.ideal a) (X b) :=
    DegreeOneChart.quotientEquiv_dehom _ _ _ _
  rw [DegreeOneChart.dehom_of_mem _ _ (Join.degree Z.ideal b)] at he
  change Z.gammaEquiv a ((ResidualZero.chartEquiv Z.ideal a).symm
    (Ideal.Quotient.mk (ResidualZero.slice Z.ideal a) (X b))) = _
  rw [← he,RingEquiv.symm_apply_apply]
  rfl

theorem basic_ratio : Z.scheme.basicOpen (Z.ratio a b) = Z.U a ⊓ Z.U b := by
  rw [ratio_eq]
  exact Stacks.ProjChartBasicOpen.basicOpen_awayToSection_mk _ _ Nat.one_pos _ _ _

theorem ratio_value (x : ProjectiveSpectrum.basicOpen Z.grading (Z.coordinate a)) :
    HomogeneousLocalization.val ((Z.ratio a b).1 x) =
      Localization.mk (Z.coordinate b)
        (⟨Z.coordinate a,x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
  rw [ratio_eq]
  refine (ProjectiveSpectrum.Proj.awayToSection_apply _ _ _ x).trans ?_
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  congr 1
  exact Subtype.ext (pow_one _)

theorem ratio_mul {W : Z.scheme.Opens} (ha : W ≤ Z.U a) (hb : W ≤ Z.U b) (j : Idx r) :
    res ha (Z.ratio a b) * res hb (Z.ratio b j) = res ha (Z.ratio a j) := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  change HomogeneousLocalization.val ((Z.ratio a b).1 ⟨x.1,ha x.2⟩ *
    (Z.ratio b j).1 ⟨x.1,hb x.2⟩) = HomogeneousLocalization.val ((Z.ratio a j).1 ⟨x.1,ha x.2⟩)
  rw [val_mul]
  erw [Z.ratio_value a b ⟨x.1,ha x.2⟩,Z.ratio_value b j ⟨x.1,hb x.2⟩,
    Z.ratio_value a j ⟨x.1,ha x.2⟩,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul]
  ring

end NcCubic.Paper.LowTwist.Variety
