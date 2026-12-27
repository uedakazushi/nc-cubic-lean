/- The fibre inclusion in the space of pairs specializes the cubic
coefficients and preserves the tensor. This identifies its effect on
complex points in the coordinates used to define the rank strata. -/
module
public import NcCubic.PolarRelativeFibre
public import NcCubic.PaperRelativeSchemeSpace

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory SchemeOrbit Family
open RelativeAction RelativeScheme JacobiEquations
open ProjectiveAut (Poisson)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {N : ℕ} (F : Equation N ℂ) {A : Type} [CommRing A] [Algebra ℂ A]

def pairAt (x : ChartAlgebra F.form →ₐ[ℂ] A) : Couple N A :=
  ⟨(fixedCubic F A,(solutions F.form x).val),(solutions F.form x).property⟩

def specialize : PairRing N →ₐ[ℂ] ChartAlgebra F.form :=
  (pairPoints N _).symm (pairAt F (AlgHom.id ℂ _))

theorem pairAt_spec (x : ChartAlgebra F.form →ₐ[ℂ] A) :
    pairPoints N A (x.comp (specialize F)) = pairAt F x := by
  rw [pairPoints_base,specialize,Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · exact fixedCubic_base F x
  · exact (solutions_comp F.form x (AlgHom.id ℂ _)).symm

theorem fullPair_is_map [NeZero N] {T : Over Base} (x : T ⟶ Poisson F) :
    fullPair F x = x ≫ affineMap (specialize F) := by
  apply (valuePair N T).injective
  rw [value_fullPair]
  change pairAt F (hom _ T x) = pairPoints N _ (hom _ T (x ≫ affineMap (specialize F)))
  rw [hom_post,pairAt_spec]

theorem evaluate_spec (x : ChartAlgebra F.form →ₐ[ℂ] ℂ) :
    Relative.evaluate F.form (solutions F.form x).val =
      (x.comp (specialize F)).comp (Ideal.Quotient.mkₐ ℂ (Relative.equations N)) := by
  have h := pairPoints_spec (x.comp (specialize F))
  rw [pairAt_spec] at h
  change Relative.evaluate (MvPolynomial.map (RingHom.id ℂ) F.form)
    (solutions F.form x).val = _ at h
  rwa [MvPolynomial.map_id] at h

def fixedPoint (x : ChartAlgebra F.form →ₐ[ℂ] ℂ) : (Poisson F).left :=
  (⟨RingHom.ker x.toRingHom,RingHom.ker_isPrime _⟩ : PrimeSpectrum (ChartAlgebra F.form))

variable [NeZero N] (hN : 0 < N)

theorem inclusion_at (x : ChartAlgebra F.form →ₐ[ℂ] ℂ) :
    (space hN ((inclusion F hN).left (fixedPoint F x))).val =
      Relative.point F.form (solutions F.form x).val := by
  change ambient N ((totalInc hN).left ((inclusion F hN).left (fixedPoint F x))) = _
  rw [← Scheme.Hom.comp_apply,← Over.comp_left,inclusion_inc,fullPair_is_map,Category.id_comp]
  apply PrimeSpectrum.ext
  ext p
  change x (specialize F (Ideal.Quotient.mk _ p)) = 0 ↔
    Relative.evaluate F.form (solutions F.form x).val p = 0
  rw [evaluate_spec]
  rfl

end NcCubic.Paper.RelativeFibre
