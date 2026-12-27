/- All of the split-fourfold geometry on an input closed immersion.
The two powers are the ideal sheaves formed from the given bivector
on its domain. Their direct and inverse images are compared as ideals. -/
module
public import NcCubic.PaperEllipticOriginalCriterion
public import NcCubic.PaperEllipticOriginalModular

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Geometry
open Degeneracy (space)
open Bondal (powerIdeal RatioTable)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Z Y : Scheme} {p : Z ⟶ Y} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    (π : AlgebraicBivector p) {g : Forms} (hg : FixedSmooth g)

namespace Original
variable (hr : r.ker = H hg) (I : Z.IdealSheafData)

/-- The coproduct and each of its components are over Z itself. -/
def TwoCurves : Prop :=
  ∃! e : (∐ fun s => (E hg s).subscheme) ≅ I.subscheme,
    e.hom ≫ I.subschemeι = Sigma.desc (curve r hg hr) ∧
    ∀ s, IsClosedImmersion (Sigma.ι (fun t => (E hg t).subscheme) s ≫ e.hom) ∧
      Sigma.ι (fun t => (E hg t).subscheme) s ≫ e.hom ≫ I.subschemeι = curve r hg hr s

theorem two_curves (h : DegeneracySupport.SplitsOver r I (E hg)) : TwoCurves r hg hr I := by
  obtain ⟨e,⟨he,hc⟩,_⟩ := h
  have h' (s : Fin 2) : Sigma.ι (fun t => (E hg t).subscheme) s ≫ e.hom ≫ I.subschemeι =
      curve r hg hr s := by
    apply (cancel_mono r).mp
    rw [Category.assoc,Category.assoc,curve_comp]
    exact (hc s).2
  have hu : e.hom ≫ I.subschemeι = Sigma.desc (curve r hg hr) := by
    apply Sigma.hom_ext
    intro s
    rw [h',Sigma.ι_comp_desc]
  exact ⟨e,⟨hu,fun s => ⟨(hc s).1,h' s⟩⟩,fun d hd =>
    Iso.ext ((cancel_mono I.subschemeι).mp (hd.1.trans hu.symm))⟩

end Original

/-- The two degeneracy schemes on the given hypersurface, with their
embeddings in the adapted projective space, actual affine chart rings
and an intrinsic tangent computation for the modular field. -/
structure OriginalGeometry : Prop where
  adapted : PurelyElliptic hg
  cubic : r.ker = H hg
  brackets : RatioTable r π (potentials g)
  image : ∀ j, ((powerIdeal π j).subschemeι ≫ r).ker = rankIdeal hg j
  pullback : ∀ j, (rankIdeal hg j).comap r = powerIdeal π j
  pfaffian : ((powerIdeal π 1).subschemeι ≫ r).ker = D hg
  divisor : (D hg).comap r = powerIdeal π 1
  identifies : ∃! e : (powerIdeal π 1).subscheme ≅ (D hg).subscheme,
    e.hom ≫ (D hg).subschemeι = (powerIdeal π 1).subschemeι ≫ r ∧
      IsPullback (powerIdeal π 1).subschemeι e.hom r (D hg).subschemeι
  integral : IsIntegral (powerIdeal π 1).subscheme
  reduced : IsReduced (powerIdeal π 1).subscheme
  irreducible : IrreducibleSpace (powerIdeal π 1).subscheme
  normal : IsNormal (powerIdeal π 1).subscheme
  cartier : Stacks.Divisors.IsEffectiveCartierDivisor (powerIdeal π 1)
  principal : ∀ u s, (powerIdeal π 1).ideal (Original.openAt r u) =
    Ideal.span {Original.value r u (term g s)}
  zero : ((powerIdeal π 0).subschemeι ≫ r).ker = E hg 0 ⊓ E hg 1
  zero_reduced : IsReduced (powerIdeal π 0).subscheme
  zero_pair : powerIdeal π 0 = (Original.curve r hg cubic 0).ker ⊓ (Original.curve r hg cubic 1).ker
  splits : DegeneracySupport.SplitsOver r (powerIdeal π 0) (E hg)
  components : Original.TwoCurves r hg cubic (powerIdeal π 0)
  singular_reduction : ((singular hg).comap r).radical = powerIdeal π 0
  singular_ideal : ∀ u, ((singular hg).comap r).ideal (Original.openAt r u) =
    (powerIdeal π 1).ideal (Original.openAt r u) ⊔
    Ideal.span (Set.range fun i => Original.value r u (minors g i))
  nonsmooth : Original.SingularCriterion r (powerIdeal π 1) (powerIdeal π 0)
  multiplicity : ∀ s, Original.OrderThree r hg cubic (powerIdeal π 1) s
  modular : Original.NonzeroModular r π (g := g)

theorem originalGeometry (hr : r.ker = H hg) (ht : RatioTable r π (potentials g))
    (h : ∀ j, ((powerIdeal π j).subschemeι ≫ r).ker = rankIdeal hg j) :
    OriginalGeometry r π hg := by
  have hi := (h 1).trans (pfaffian hg)
  have hd := Original.comap_of_image r hi
  obtain ⟨e,he⟩ := closed_iso _ _ hi
  have := integral_sheaf hg
  have := normal_sheaf hg
  have : IsIntegral (powerIdeal π 1).subscheme := IsIntegral.of_isIso e.inv
  obtain ⟨v,_⟩ := closed_iso _ _ (h 0)
  have := zero_reduced hg
  have hs := DegeneracySupport.splitsOver_of_image r _ _ (h 0) (zero_splits hg)
  refine ⟨purelyElliptic hg,hr,ht,h,fun j => Original.comap_of_image r (h j),
    hi,hd,?_,inferInstance,inferInstance,inferInstance,isNormal_of_smooth e.hom,
    Original.cartier r hg hr _ hi,Original.principal r hg hr _ hi,
    (h 0).trans (zero_pair hg),isReduced_of_isOpenImmersion v.hom,
    Original.zero_pair_on r hg hr _ (h 0),hs,Original.two_curves r hg hr _ hs,
    Original.singular_radical r hg hr _ (h 0),Original.singular_ideal r hg hr _ hi,
    Original.criterion r hg hr _ _ hi (h 0),Original.order_three r hg hr _ hi,
    Original.nonzeroModular r π hg hr ht (h 0)⟩
  refine ⟨e,⟨he,?_⟩,fun d hd' => Iso.ext ((cancel_mono (D hg).subschemeι).mp (hd'.1.trans he.symm))⟩
  exact isPullback_of_isClosedImmersion _ _ _ _ he.symm
    (by rw [Scheme.IdealSheafData.ker_subschemeι,Scheme.IdealSheafData.ker_subschemeι,hd])

end NcCubic.Paper.Split
