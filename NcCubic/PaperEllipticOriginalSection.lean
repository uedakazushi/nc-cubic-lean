/- The specified canonical global section exists on every closed
model in the original coordinates. The scalars on the adapted
charts agree with those of the original structure morphism. -/
module
public import NcCubic.PaperEllipticOriginalData
public import NcCubic.PaperFibresOriginal
public import NcCubic.Geometry.HypersurfaceGlobalRelative

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry
open Geometry.CanonicalHypersurface (embedding)
open Geometry.CotangentCoordinates Fibres.Weighted.Coordinates
open Bondal (powerIdeal)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {g : Forms} (hg : FixedSmooth g) {F : CubicPolynomial 6}
    (b : Basis) (he : polynomialInBasis F b = equation g)
    {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5)
    [IsClosedImmersion ι] (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {F})

include hg he hF hi in
theorem modelSmooth : Smooth (ι ≫ projToSpecCoeff ℂ 5) := by
  obtain ⟨_,_,hs⟩ := smooth_basis hg b he
  obtain ⟨v,hv⟩ := input_iso (n := 4) ι hF hi
  change Smooth (embedding F hF ≫ projToSpecCoeff ℂ 5) at hs
  have heq : ι = v.inv ≫ embedding F hF := by rw [← hv,Iso.inv_hom_id_assoc]
  rw [heq,Category.assoc]
  infer_instance

/-- The global Poisson candidate specified by the two oriented
Jacobian brackets, with the given basis and no undetermined scalar. -/
def standard : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5) := by
  have := modelSmooth hg b he ι hF hi
  exact hypersurfaceBivector ι F (datum hg b he).tensor hF hi

omit [IsClosedImmersion ι] in
theorem constants (u : Coord) :
    (Original.value (ι ≫ (ambientIso b).inv) u).comp C =
      AffineSmoothness.coefficientMap (ι ≫ projToSpecCoeff ℂ 5) (ι ⁻¹ᵁ BondalRatio.pull b u) := by
  apply RingHom.ext
  intro c
  exact (congrArg (ι.app (BondalRatio.pull b u)).hom (BondalRatio.q_C b u c)).trans
    (hypersurface_coefficientMap_pullback ι (BondalRatio.pull b u) c).symm

omit [IsClosedImmersion ι] in
theorem divisor_constants (I : Z.IdealSheafData) (u : Coord) :
    (Original.value (I.subschemeι ≫ ι ≫ (ambientIso b).inv) u).comp C =
      AffineSmoothness.coefficientMap (I.subschemeι ≫ ι ≫ projToSpecCoeff ℂ 5)
        (I.subschemeι ⁻¹ᵁ (ι ⁻¹ᵁ BondalRatio.pull b u)) :=
  constants b (I.subschemeι ≫ ι) u

/-- Nonsmoothness over the original structure morphism at an
arbitrary prime of the divisor, tested by its rank-zero ideal. -/
def SingularPrimes (I K : Z.IdealSheafData) : Prop :=
  ∀ u, letI : Algebra ℂ (Original.B (ι ≫ (ambientIso b).inv) I u) :=
    (AffineSmoothness.coefficientMap (I.subschemeι ≫ ι ≫ projToSpecCoeff ℂ 5)
      (I.subschemeι ⁻¹ᵁ (ι ⁻¹ᵁ BondalRatio.pull b u))).toAlgebra
    ∀ (q : Ideal (Original.B (ι ≫ (ambientIso b).inv) I u)) [q.IsPrime],
      ¬ Algebra.IsSmoothAt ℂ q ↔ K.ideal (Original.openAt (ι ≫ (ambientIso b).inv) u) ≤
        q.comap (Original.toB (ι ≫ (ambientIso b).inv) I u)

theorem singularPrimes (I K : Z.IdealSheafData)
    (h : Original.SingularCriterion (ι ≫ (ambientIso b).inv) I K) : SingularPrimes b ι I K := by
  intro u
  rw [← divisor_constants b ι I u]
  exact h u

/-- The actual section, specifying the unique ambient extension in
the same basis. Its two powers have the advertised geometry on Z. -/
structure OriginalSection (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5)) : Prop where
  smooth : Smooth (ι ≫ projToSpecCoeff ℂ 5)
  nonzero : π ≠ 0
  jacobi : BivectorSatisfiesJacobi _ π
  display : NormalDisplay ι F hF hi π (datum hg b he)
  rank : Generic.Rank ι F hF hi π 4
  unique : ∀ π', HasStandardRepresentative ι F hF hi π' (datum hg b he).tensor ↔ π' = π
  extension : ∃! τ : AlgebraicBivector (ambientProjection 5), Extends ι τ π ∧
    (∀ τ', Extends ι τ' π → τ' = τ) ∧ BivectorSatisfiesJacobi _ τ ∧
    DegeneracySupport.OriginalData ι π (datum hg b he) τ (planes hg)
  geometry : OriginalGeometry (ι ≫ (ambientIso b).inv) π hg
  singular : SingularPrimes b ι (powerIdeal π 1) (powerIdeal π 0)

theorem original : OriginalSection hg b he ι hF hi (standard hg b he ι hF hi) := by
  have := modelSmooth hg b he ι hF hi
  have hn := (smooth_basis hg b he).1
  let T := datum hg b he
  let π := hypersurfaceBivector ι F T.tensor hF hi
  obtain ⟨hπ,hj,hD⟩ := canonical_normal (n := 4) (by decide) ι hn hF hi T
  have hx := support_from_blocks (n := 4) (by decide) ι hn hF hi T (planes hg)
  have hG : OriginalGeometry (ι ≫ (ambientIso b).inv) π hg := by
    obtain ⟨_,⟨_,_,_,ho⟩,_⟩ := hx
    obtain ⟨τ,hτ,_,_,hbr,_⟩ := hD.2.2
    have ht := Bondal.ambient_table hF T.tensor T.basis T.f T.block T.sum_eq τ hbr
    have hu := Bondal.restricted_table ι T.basis T.f τ π hτ ht
    exact originalGeometry _ _ _ ho.equation hu ho.cubic_image
  exact ⟨inferInstance,hπ,hj,hD,Generic.of_display ι F hF hi hD,
    canonical_unique (n := 4) ι hF hi T.tensor,hx,hG,singularPrimes b ι _ _ hG.nonsmooth⟩

theorem of_standard (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5))
    (hp : HasStandardRepresentative ι F hF hi π (datum hg b he).tensor) :
    OriginalSection hg b he ι hF hi π := by
  have h := original hg b he ι hF hi
  rw [(h.unique π).mp hp]
  exact h

theorem canonical :
    OriginalSection hg b he (embedding F hF) hF (definingIdeal F hF)
      (standard hg b he (embedding F hF) hF (definingIdeal F hF)) :=
  original hg b he _ _ _

end NcCubic.Paper.Split
