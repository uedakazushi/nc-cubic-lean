/- Separating the normal variables, over an arbitrary closed slice of the center. -/
module

public import NcCubic.PaperThickeningBasis
public import NcCubic.Statement
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public noncomputable section
namespace NcCubic.Paper.FermatThickening
open MvPolynomial
open scoped TensorProduct

/-- The truncated algebra commutes with base change, including passage to any fiber. -/
def baseChange (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (σ : Type*) :
    S ⊗[R] Transverse R σ ≃ₐ[S] Transverse S σ := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv S _ _ (squares R σ)).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv R S) ?_)
  simp only [squares, Ideal.map_span, ← Set.range_comp, Function.comp_def]
  congr 1
  congr 1
  funext i
  simp [Algebra.TensorProduct.includeRight_apply, algebraTensorAlgEquiv_tmul]

abbrev Ambient (k m : ℕ) := MvPolynomial (BlockIndex k m) ℂ
abbrev Central (m : ℕ) := MvPolynomial (Fin m) ℂ

variable (k m : ℕ)

def squareIdeal : Ideal (Ambient k m) :=
  Ideal.span (Set.range fun i : Active k => X (.inl i) ^ 2)

def centerIdeal : Ideal (Ambient k m) :=
  Ideal.span (Set.range fun i : Active k => X (.inl i))

variable {m}

def liftCenter : Central m →+* Ambient k m := (rename Sum.inr).toRingHom

/-- Separate active variables from central coefficients and reduce coefficients mod I. -/
def splitAt (I : Ideal (Central m)) :
    Ambient k m →+* MvPolynomial (Active k) (Central m ⧸ I) :=
  (MvPolynomial.map (Ideal.Quotient.mk I)).comp (sumRingEquiv ℂ (Active k) (Fin m)).toRingHom

theorem splitAt_surjective (I : Ideal (Central m)) : Function.Surjective (splitAt k I) :=
  (map_surjective _ Ideal.Quotient.mk_surjective).comp (sumRingEquiv ℂ (Active k) (Fin m)).surjective

theorem splitAt_active (I : Ideal (Central m)) (i : Active k) :
    splitAt k I (X (.inl i)) = X i := by
  simp [splitAt]

theorem splitAt_central (I : Ideal (Central m)) (i : Fin m) :
    splitAt k I (X (.inr i)) = C (Ideal.Quotient.mk I (X i)) := by
  simp [splitAt]

theorem splitAt_kernel (I : Ideal (Central m)) :
    RingHom.ker (splitAt k I) = I.map (liftCenter k) := by
  let e := (sumRingEquiv ℂ (Active k) (Fin m)).toRingHom
  have he : e.comp (liftCenter k) = C := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [e, liftCenter]
  rw [splitAt, ← RingHom.comap_ker, MvPolynomial.ker_map, Ideal.mk_ker, ← he, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective e (sumRingEquiv ℂ (Active k) (Fin m)).bijective

theorem splitAt_squares (I : Ideal (Central m)) :
    (squareIdeal k m).map (splitAt k I) = squares (Central m ⧸ I) (Active k) := by
  simp only [squareIdeal, squares, Ideal.map_span, ← Set.range_comp, Function.comp_def,
    map_pow, splitAt_active]

def toThickening (I : Ideal (Central m)) :
    Ambient k m →+* Transverse (Central m ⧸ I) (Active k) :=
  (Ideal.Quotient.mk _).comp (splitAt k I)

theorem toThickening_kernel (I : Ideal (Central m)) :
    RingHom.ker (toThickening k I) = squareIdeal k m ⊔ I.map (liftCenter k) := by
  rw [toThickening, ← RingHom.comap_ker, Ideal.mk_ker, ← splitAt_squares,
    Ideal.comap_map_of_surjective _ (splitAt_surjective k I),
    ← RingHom.ker_eq_comap_bot, splitAt_kernel]

def splitEquiv (I : Ideal (Central m)) :
    Ambient k m ⧸ (squareIdeal k m ⊔ I.map (liftCenter k)) ≃+*
      Transverse (Central m ⧸ I) (Active k) :=
  (Ideal.quotEquivOfEq (toThickening_kernel k I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := toThickening k I)
      (Ideal.Quotient.mk_surjective.comp (splitAt_surjective k I)))

theorem splitEquiv_mk (I : Ideal (Central m)) (p : Ambient k m) :
    splitEquiv k I (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (splitAt k I p) := by
  rw [splitEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

end NcCubic.Paper.FermatThickening
