/- On the projective charts of the original rank-two locus, the
nonsmooth primes are exactly those containing the rank-zero ideal. -/
module
public import NcCubic.PaperEllipticOriginalSingular

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial
open Degeneracy (space chart normalize)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra

theorem smoothAt_equiv {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    (e : R ≃ₐ[ℂ] T) (q : Ideal T) [q.IsPrime] :
    Algebra.IsSmoothAt ℂ (q.comap e) ↔ Algebra.IsSmoothAt ℂ q := by
  let v := IsLocalization.algEquivOfAlgEquiv (Localization.AtPrime (q.comap e))
    (Localization.AtPrime q) e (Ideal.map_primeCompl_comap_of_surjective e e.surjective q)
  exact ⟨fun _ => Algebra.FormallySmooth.of_equiv v,
    fun _ => Algebra.FormallySmooth.of_equiv v.symm⟩

variable {Z : Scheme} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (I K : Z.IdealSheafData) (hi : (I.subschemeι ≫ r).ker = D hg)
    (hz : (K.subschemeι ≫ r).ker = rankIdeal hg 0)
    (u : Coord)

abbrev B := A (I.subschemeι ≫ r) u
def toB : A r u →+* B r I u := (I.subschemeι.app (openAt r u).1).hom

theorem toB_ker : RingHom.ker (toB r I u) = I.ideal (openAt r u) := by
  have h := congrArg (fun J : Z.IdealSheafData => J.ideal (openAt r u)) I.ker_subschemeι
  rw [Scheme.Hom.ker_apply] at h
  exact h

include hi in
theorem divisor_ker :
    RingHom.ker (value (I.subschemeι ≫ r) u) = ideal hg u := by
  rw [value,← RingHom.comap_ker,show RingHom.ker (restrict (I.subschemeι ≫ r) u) =
    (D hg).ideal (chart u) by rw [← hi,Scheme.Hom.ker_apply]; rfl,
    ← Split.divisor_ker,chart_image,Ideal.comap_map_of_surjective' _ (Singular.normalization u).1,
    (Singular.normalization u).2]
  rfl

include hi in
theorem presentation :
    letI : Algebra ℂ (B r I u) := ((value (I.subschemeι ≫ r) u).comp C).toAlgebra
    ∃ e : (S ⧸ ideal hg u) ≃ₐ[ℂ] B r I u, ∀ f : S,
      e (Ideal.Quotient.mk (ideal hg u) f) = toB r I u (value r u f) := by
  let : Algebra ℂ (B r I u) := ((value (I.subschemeι ≫ r) u).comp C).toAlgebra
  let e := (Ideal.quotEquivOfEq (divisor_ker r hg I hi u).symm).trans
    (RingHom.quotientKerEquivOfSurjective (value_surjective (I.subschemeι ≫ r) u))
  have he (f : S) : e (Ideal.Quotient.mk (ideal hg u) f) = value (I.subschemeι ≫ r) u f := by
    unfold e
    rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact ⟨{ e with commutes' := fun c => he (C c) },he⟩

def SingularCriterion : Prop :=
  ∀ u, letI : Algebra ℂ (B r I u) := ((value (I.subschemeι ≫ r) u).comp C).toAlgebra
    ∀ (q : Ideal (B r I u)) [q.IsPrime],
      ¬ Algebra.IsSmoothAt ℂ q ↔ K.ideal (openAt r u) ≤ q.comap (toB r I u)

include hr hi hz in
theorem criterion : SingularCriterion r I K := by
  intro a
  let : Algebra ℂ (B r I a) := ((value (I.subschemeι ≫ r) a).comp C).toAlgebra
  intro q hq
  obtain ⟨e,he⟩ := presentation r hg I hi a
  have hI : I.ideal (openAt r a) ≤ q.comap (toB r I a) := by
    rw [← toB_ker,RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hp : (q.comap (toB r I a)).IsPrime := inferInstance
  rw [← smoothAt_equiv e q,singular_chart,reduced_ideal r hg hr I K hi hz,
    hp.radical_le_iff,sup_le_iff,and_iff_right hI,Ideal.span_le,Set.range_subset_iff]
  apply forall_congr'
  intro i
  change e (Ideal.Quotient.mk _ _) ∈ q ↔ toB r I a (value r a _) ∈ q
  rw [he]

end NcCubic.Paper.Split.Original
