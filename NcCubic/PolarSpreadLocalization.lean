/- Spreading finite families of elements, invertibility and polynomial
identities from a stalk to a principal neighbourhood. Equalities over
a localisation may require further shrinking in the presence of
zero divisors. -/
module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.Spread
open MvPolynomial
variable {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime]

abbrev Stalk := Localization.AtPrime p
abbrev Neighbourhood (t : p.primeCompl) := Localization.Away (t : A)
variable (t u : p.primeCompl)

def germ : Neighbourhood p t →+* Stalk p :=
  IsLocalization.Away.lift (t : A)
    (IsLocalization.map_units (Stalk p) t)

theorem germ_comp : (germ p t).comp (algebraMap A _) = algebraMap A (Stalk p) :=
  IsLocalization.Away.lift_comp _ _

theorem germ_algebraMap (a : A) : germ p t (algebraMap A _ a) = algebraMap A (Stalk p) a :=
  DFunLike.congr_fun (germ_comp p t) a

def nextMap : Neighbourhood p t →+* Neighbourhood p (t*u) :=
  IsLocalization.Away.awayToAwayRight (t : A) (u : A)

theorem next_algebraMap (a : A) :
    nextMap p t u (algebraMap A _ a) = algebraMap A (Neighbourhood p (t*u)) a :=
  IsLocalization.Away.awayToAwayRight_eq _ _ _

theorem next_comp : (nextMap p t u).comp (algebraMap A _) = algebraMap A (Neighbourhood p (t*u)) :=
  RingHom.ext (next_algebraMap p t u)

theorem germ_next : (germ p (t*u)).comp (nextMap p t u) = germ p t := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (t : A))
  rw [RingHom.comp_assoc,next_comp,germ_comp,germ_comp]

theorem germ_next_apply (x : Neighbourhood p t) :
    germ p (t*u) (nextMap p t u x) = germ p t x :=
  DFunLike.congr_fun (germ_next p t u) x

/-- No compatibility of the elements is needed at this stage. -/
theorem lift_entries {ι : Type*} [Finite ι] (x : ι → Stalk p) :
    ∃ (v : p.primeCompl) (y : ι → Neighbourhood p v), ∀ i, germ p v (y i) = x i := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples_of_finite p.primeCompl x
  choose y hy using hv
  let a := IsLocalization.Away.invSelf (S := Neighbourhood p v) (v : A)
  refine ⟨v,fun i => algebraMap A _ (y i) * a,fun i => ?_⟩
  have he : algebraMap A (Stalk p) (y i) = algebraMap A (Stalk p) (v : A) * x i := by
    rw [← Algebra.smul_def]
    exact hy i
  rw [map_mul,germ_algebraMap,he,← germ_algebraMap p v (v : A),mul_right_comm,← map_mul,
    IsLocalization.Away.mul_invSelf,map_one,one_mul]

/-- A unit at the specified prime becomes a unit on a smaller
principal open. -/
theorem shrink_unit (x : Neighbourhood p t) (hx : IsUnit (germ p t x)) :
    ∃ v : p.primeCompl, IsUnit (nextMap p t v x) := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (t : A) x
  have hu : IsUnit (algebraMap A (Stalk p) a) := by
    rw [← germ_algebraMap p t,← ha,map_mul]
    exact hx.mul ((IsLocalization.Away.algebraMap_pow_isUnit _ _).map _)
  let v : p.primeCompl := ⟨a,(IsLocalization.AtPrime.isUnit_to_map_iff _ p a).mp hu⟩
  have hv : IsUnit (algebraMap A (Neighbourhood p (t*v)) a) :=
    IsLocalization.Away.isUnit_of_dvd ((t:A) * a) (dvd_mul_left _ _)
  rw [← next_algebraMap p t v,← ha,map_mul] at hv
  exact ⟨v,isUnit_of_mul_isUnit_left hv⟩

theorem annihilate (x : Neighbourhood p t) (hx : germ p t x = 0) :
    ∃ v : p.primeCompl, algebraMap A (Neighbourhood p t) (v : A) * x = 0 := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (t : A) x
  have hz : algebraMap A (Stalk p) a = 0 := by
    rw [← germ_algebraMap p t,← ha,map_mul,hx,zero_mul]
  obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl (Stalk p) a).mp hz
  refine ⟨v,?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Neighbourhood p t) (t:A) n).mul_right_cancel
  rw [mul_assoc,ha,← map_mul,hv,map_zero,zero_mul]

/-- One further principal restriction makes all coefficients zero,
so the polynomial identity is valid over the entire neighbourhood. -/
theorem shrink_zero {σ : Type*} (P : MvPolynomial σ (Neighbourhood p t))
    (h : map (germ p t) P = 0) :
    ∃ v : p.primeCompl, map (nextMap p t v) P = 0 := by
  classical
  have hz (d : σ →₀ ℕ) : germ p t (P.coeff d) = 0 := by
    rw [← coeff_map,h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  choose w hw using fun d => annihilate p t (P.coeff d) (hz d)
  let v := ∏ d ∈ P.support, w d
  refine ⟨v,?_⟩
  apply MvPolynomial.ext
  intro d
  rw [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_cases hd : d ∈ P.support
  · have hwv : (w d : A) ∣ (v : A) :=
      map_dvd (Submonoid.subtype p.primeCompl) (Finset.dvd_prod_of_mem w hd)
    have hu : IsUnit (algebraMap A (Neighbourhood p (t*v)) (w d : A)) :=
      IsLocalization.Away.isUnit_of_dvd ((t:A) * (v:A)) (dvd_mul_of_dvd_right hwv _)
    apply hu.mul_left_cancel
    rw [mul_zero,← next_algebraMap p t v,← map_mul,hw,map_zero]
  · rw [notMem_support_iff.mp hd,map_zero]

end NcCubic.Paper.Moving.Spread
