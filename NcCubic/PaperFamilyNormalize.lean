/- Normalization on a standard projective chart, uniqueness there,
and the standard open cover after any base change. -/
module
public import NcCubic.PaperFamilyAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A] (d : Coeff N)

theorem scale_coeff (F : Equation N A) (u : Aˣ) :
    coefficients (F.scale u).form d = (u : A) * coefficients F.form d :=
  coeff_C_mul _ _ _

def standard (d : Coeff N) (x : LocalTotal N A) : Prop :=
  ∃ y : Representative N A, LocalTotal.localClass y = x ∧ IsUnit (coefficients y.equation.form d)

theorem standard_iff (x : Representative N A) :
    standard d (LocalTotal.localClass x) ↔ IsUnit (coefficients x.equation.form d) := by
  constructor
  · rintro ⟨y,he,hy⟩
    obtain ⟨u,rfl⟩ := (LocalTotal.localClass_eq_iff y x).mp he
    exact (scale_coeff d y.equation u).symm ▸ u.isUnit.mul hy
  · exact fun h => ⟨x,rfl,h⟩

theorem standard_cover (hN : 0 < N) (F : Equation N A) (p : PrimeSpectrum A) :
    ∃ d : Coeff N, coefficients F.form d ∉ p.asIdeal := by
  by_contra! h
  have he : Ideal.span (Set.range (coefficients F.form)) ≤ p.asIdeal :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  rw [F.coefficients_span hN] at he
  exact p.isPrime.ne_top (top_unique he)

theorem normalize (x : LocalTotal N A) (hx : standard d x) :
    ∃! y : Representative N A, LocalTotal.localClass y = x ∧ coefficients y.equation.form d = 1 := by
  obtain ⟨y,rfl,u,hu⟩ := hx
  let z := y.scale u⁻¹
  have hz : coefficients z.equation.form d = 1 := by
    change coefficients (y.equation.scale u⁻¹).form d = 1
    rw [scale_coeff,← hu,Units.inv_mul]
  have he : LocalTotal.localClass z = LocalTotal.localClass y := LocalTotal.scale_class _ _
  refine ⟨z,⟨he,hz⟩,?_⟩
  rintro w ⟨hw,hd⟩
  obtain ⟨a,rfl⟩ := (LocalTotal.localClass_eq_iff z w).mp (he.trans hw.symm)
  change coefficients (z.equation.scale a).form d = 1 at hd
  rw [scale_coeff,hz,mul_one] at hd
  rw [show a = 1 from Units.ext hd,z.scale_one]

abbrev LocalSolutions (N : ℕ) (A : Type*) [CommRing A] :=
  {x : LocalTotal N A // LocalTotal.ideal x = ⊥}

/-- Points on the nonreduced relative Jacobi scheme in this open. -/
abbrev InChart (d : Coeff N) (A : Type*) [CommRing A] :=
  {x : LocalSolutions N A // standard d x.val}

abbrev NormalizedSolutions (d : Coeff N) (A : Type*) [CommRing A] :=
  {y : Representative N A // coefficients y.equation.form d = 1 ∧ Jacobi y.equation.form y.tensor}

def normalizedClass (y : NormalizedSolutions d A) : InChart d A :=
  ⟨⟨LocalTotal.localClass y.val,(LocalTotal.ideal_zero_iff y.val).mpr y.property.2⟩,
    (standard_iff d y.val).mpr (y.property.1.symm ▸ isUnit_one)⟩

theorem normalized_bijective : Function.Bijective (normalizedClass (A := A) d) := by
  constructor
  · intro y z he
    have h := normalize d (normalizedClass d y).val.val (normalizedClass d y).property
    exact Subtype.ext (h.unique ⟨rfl,y.property.1⟩ ⟨congrArg (fun x => x.val.val) he.symm,
      z.property.1⟩)
  · intro x
    obtain ⟨y,⟨he,hy⟩,_⟩ := normalize d _ x.property
    have hj : Jacobi y.equation.form y.tensor :=
      (LocalTotal.ideal_zero_iff y).mp (he.symm ▸ x.val.property)
    exact ⟨⟨y,hy,hj⟩,Subtype.ext (Subtype.ext he)⟩

end NcCubic.Paper.Family
