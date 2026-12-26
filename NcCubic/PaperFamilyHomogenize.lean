/- Lifting a polynomial on a coefficient chart to a homogeneous
polynomial vanishing on the complement of that chart. -/
module
public import NcCubic.PaperFamilyProjectiveOpen
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} (d : Coeff N)

theorem homogeneous_restrict (p : BaseRing d) :
    ∃ (g : CoefficientRing N) (n : ℕ), 0 < n ∧ g.IsHomogeneous n ∧
      X d ∣ g ∧ restrictCoeffs d g = p := by
  let q := includeCoeffs d p
  let m := q.totalDegree
  let G := ∑ i ∈ Finset.range (m+1), X d ^ (m-i) * homogeneousComponent i q
  have hd : G.IsHomogeneous m := by
    apply IsHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ht := ((isHomogeneous_X ℂ d).pow (m-i)).mul (homogeneousComponent_isHomogeneous i q)
    rwa [one_mul,Nat.sub_add_cancel (by omega)] at ht
  refine ⟨X d * G,1+m,by omega,(isHomogeneous_X ℂ d).mul hd,dvd_mul_right _ _,?_⟩
  have he : restrictCoeffs d (X d) = 1 := by simp [restrict_X,chartCoordinates]
  simp only [G,map_mul,map_sum,map_pow,he,one_mul,one_pow]
  rw [← map_sum,sum_homogeneousComponent]
  exact DFunLike.congr_fun (restrict_include d) p

variable {R : Type*} [CommRing R] (f : CoefficientRing N →+* R) (u : Rˣ)

def normalizedMap : BaseRing d →+* R :=
  eval₂Hom (f.comp C) (fun s => (↑u⁻¹ : R) * f (X s.val))

theorem normalizedMap_coordinates (hu : f (X d) = u) (e : Coeff N) :
    normalizedMap d f u (chartCoordinates d e) = (↑u⁻¹ : R) * f (X e) := by
  by_cases h : e = d
  · subst e
    simp [chartCoordinates,hu]
  · simp [chartCoordinates,h,normalizedMap]

theorem normalize_restrict (hu : f (X d) = u)
    {g : CoefficientRing N} {n : ℕ} (hg : g.IsHomogeneous n) :
    normalizedMap d f u (restrictCoeffs d g) = (↑u⁻¹ : R)^n * f g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq => rw [map_add,map_add,ip,iq,map_add,mul_add]
  | monomial s a ha =>
    have hd : s.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact ha
    have he : eval₂Hom (f.comp C) (fun j => f (X j)) = f := by ext <;> simp
    have hh := congrArg (fun h : CoefficientRing N →+* R => h (monomial s a)) he
    rw [← hh,restrictCoeffs,eval₂Hom_monomial]
    simp only [Finsupp.prod,map_mul,map_prod,map_pow,normalizedMap_coordinates d f u hu,
      eval₂Hom_monomial,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_apply,hd]
    rw [normalizedMap,eval₂Hom_C]
    ring

theorem normalized_form (hu : f (X d) = u) :
    map f (genericForm N) = C (u : R) * map (normalizedMap d f u) (chartForm d) := by
  rw [genericForm,chartForm,map_ofCoeffs,map_ofCoeffs]
  simp only [ofCoeffs,Function.comp_apply,Finset.mul_sum,normalizedMap_coordinates d f u hu]
  apply Finset.sum_congr rfl
  intro e _
  rw [C_mul_monomial,← mul_assoc,Units.mul_inv,one_mul]

end NcCubic.Paper.Family
