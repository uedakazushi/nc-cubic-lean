/- On any affine complex base the actual Jacobi identity on all
functions on the standard affine cover is equivalent to vanishing of
the polynomial Jacobi coefficients. -/
module
public import NcCubic.PaperFamilySliceBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A] (F : Equation N A)

theorem Equation.wedge_dvd_iff (hN : 2 ≤ N) (J : TripleForm N A)
    (hd : ∀ a b c, (J a b c).IsHomogeneous 3) :
    (∀ a b c d, F.form ∣ eulerWedge3 J a b c d) ↔
    ∀ i a b c, F.chart i (eulerWedge3 J i a b c) = 0 := by
  refine ⟨fun h i a b c => F.chart_eq_zero_of_dvd i (h i a b c),fun h a b c d => ?_⟩
  have hw : (eulerWedge3 J a b c d).IsHomogeneous 4 :=
    ((((isHomogeneous_X A a).mul (hd b c d)).sub
      ((isHomogeneous_X A b).mul (hd a c d))).add
      ((isHomogeneous_X A c).mul (hd a b d))).sub
      ((isHomogeneous_X A d).mul (hd a b c))
  rw [F.dvd_iff_chart hN hw]
  intro i
  have he := congrArg (F.chart i) (wedge_identity J i a b c d)
  simpa only [map_mul,map_add,map_sub,F.chart_self,h,one_mul,mul_zero,sub_zero,add_zero] using he

variable [Algebra ℂ A]

theorem Equation.bivector_poisson_iff (hN : 5 ≤ N) (P : Exterior N A) :
    (F.bivector P).Poisson ↔ Jacobi F.form P := by
  let q := F.contract P
  have hq := F.contract_horizontal P
  have he (i a b : Fin N) :
      ((F.bivector P).bracket i).entry a b = F.chart i (eulerWedge2 q i a b) :=
    ((F.encodes_bivector P).entry i a b).symm
  rw [F.jacobi_iff hN,F.wedge_dvd_iff (by omega) _ (cyclic_degree q hq.degree)]
  unfold Bivector.Poisson
  apply forall_congr'
  intro i
  rw [Biderivation.poisson_iff]
  simp only [Biderivation.slice_jacobiator _ q (he i) hq.skew hq.degree,q]

end NcCubic.Paper.Family
