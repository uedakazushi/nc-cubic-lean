/- Proposition pg-deg-support on the given hypersurface and its
original ambient projective space. All support equalities concern all
scheme points, and the coproducts use the actual zero schemes. -/
module
public import NcCubic.PaperSupport
public import NcCubic.PaperBondal

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Geometry MvPolynomial BlockRank JacobianBlocks
open Geometry.CotangentCoordinates Fibres.Weighted.Coordinates
open Bondal (powerIdeal)
open CriticalCover (SmoothPlanes)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra

section Closed
variable {X Y : Scheme} (r : X ⟶ Y) [IsClosedImmersion r] (D : X.IdealSheafData)
    {J : Y.IdealSheafData}

theorem support_of_image (h : (D.subschemeι ≫ r).ker = J) :
    (D.support : Set X) = r ⁻¹' (J.support : Set Y) := by
  rw [← h,Scheme.Hom.support_ker,(D.subschemeι ≫ r).isClosedEmbedding.isClosed_range.closure_eq,
    ← D.range_subschemeι]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,r.isClosedEmbedding.injective hp⟩

theorem support_of_intersection (h : (D.subschemeι ≫ r).ker = r.ker ⊔ J) :
    (D.support : Set X) = r ⁻¹' (J.support : Set Y) := by
  rw [support_of_image r D h,Scheme.IdealSheafData.support_sup]
  ext x
  exact and_iff_right (Scheme.Hom.range_subset_ker_support r ⟨x,rfl⟩)

variable {ι : Type} (B : ι → Y.IdealSheafData)

/-- An isomorphism over the chosen ambient scheme, with each component
mapping to the prescribed closed subscheme. -/
def SplitsOver : Prop :=
  ∃! e : (∐ fun i => (B i).subscheme) ≅ D.subscheme,
    e.hom ≫ D.subschemeι ≫ r = Sigma.desc (fun i => (B i).subschemeι) ∧
    ∀ i, IsClosedImmersion (Sigma.ι (fun i => (B i).subscheme) i ≫ e.hom) ∧
      Sigma.ι (fun i => (B i).subscheme) i ≫ e.hom ≫ D.subschemeι ≫ r =
        (B i).subschemeι

theorem splitsOver_of_image (h : (D.subschemeι ≫ r).ker = J) (hs : Splits J B) :
    SplitsOver r D B := by
  obtain ⟨c,hc⟩ := hs
  have hk : (D.subschemeι ≫ r).ker = J.subschemeι.ker := h.trans J.ker_subschemeι.symm
  let u := IsClosedImmersion.lift (D.subschemeι ≫ r) J.subschemeι hk.le
  have : IsIso u := IsClosedImmersion.isIso_lift _ _ hk
  let e := c ≪≫ asIso u
  have he : e.hom ≫ D.subschemeι ≫ r = Sigma.desc (fun i => (B i).subschemeι) := by
    change (c.hom ≫ u) ≫ D.subschemeι ≫ r = _
    rw [Category.assoc,show u ≫ D.subschemeι ≫ r = J.subschemeι from
      IsClosedImmersion.lift_fac _ _ _,hc]
  refine ⟨e,⟨he,?_⟩,?_⟩
  · intro i
    let t := Sigma.ι (fun i => (B i).subscheme) i
    have ht : t ≫ e.hom ≫ D.subschemeι ≫ r = (B i).subschemeι := by
      rw [he]
      exact Sigma.ι_comp_desc (fun i => (B i).subschemeι) i
    have : IsClosedImmersion ((t ≫ e.hom) ≫ D.subschemeι ≫ r) := by
      rw [Category.assoc,ht]
      infer_instance
    exact ⟨IsClosedImmersion.of_comp_isClosedImmersion (t ≫ e.hom) (D.subschemeι ≫ r),ht⟩
  · intro d hd
    exact Iso.ext ((cancel_mono (D.subschemeι ≫ r)).mp (hd.1.trans he.symm))

end Closed

private theorem adapt {k m : ℕ} {G : Poly k m} {f : Potentials k m}
    (hG : G.IsHomogeneous 3) (hp : SmoothPlanes f) (e : G = PlaneGradient.total f) :
    Degeneracy.cubicIdeal hG = hypersurface hp ∧
      ∀ r, Degeneracy.ambientIdeal hG (r+1) = degeneration hp r := by
  subst G
  exact ⟨rfl,fun _ => rfl⟩

variable {n : ℕ} {Z : Scheme} {F : CubicPolynomial (n+2)}
    (ι : Z ⟶ ProjectiveAmbient (n+1))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1)))
    (D : BlockData F) (τ : AlgebraicBivector (ambientProjection (n+1)))
    (hp : SmoothPlanes D.f)

/-- The projective equations and both decompositions for the actual
bivectors. The projective change of coordinates is that of the given
normal display, and the same change is used at every rank. -/
structure OriginalData : Prop where
  adapted : Data hp
  equation : (ι ≫ (ambientIso D.basis).inv).ker = hypersurface hp
  ambient_image : ∀ r, ((powerIdeal τ r).subschemeι ≫ (ambientIso D.basis).inv).ker =
    degeneration hp r
  cubic_image : ∀ r, ((powerIdeal π r).subschemeι ≫ ι ≫ (ambientIso D.basis).inv).ker =
    hypersurface hp ⊔ degeneration hp r
  intersection : ∀ r, ((powerIdeal π r).subschemeι ≫ ι).ker = ι.ker ⊔ powerIdeal τ r
  ambient_support : ∀ r, ((powerIdeal τ r).support : Set (ProjectiveAmbient (n+1))) =
    (ambientIso D.basis).inv ⁻¹' rankSupport hp r
  cubic_support : ∀ r, ((powerIdeal π r).support : Set Z) =
    (ι ≫ (ambientIso D.basis).inv) ⁻¹' rankSupport hp r
  preimage : ∀ r, ((powerIdeal π r).support : Set Z) =
    ι ⁻¹' ((powerIdeal τ r).support : Set (ProjectiveAmbient (n+1)))
  ambient_zero : SplitsOver (ambientIso D.basis).inv (powerIdeal τ 0) (parts hp (delta hp))
  cubic_zero : SplitsOver (ι ≫ (ambientIso D.basis).inv) (powerIdeal π 0) (parts hp (residual hp))

variable [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (hD : NormalDisplay ι F hF hi π D)

include hne hD in
theorem original_of_extension (he : Extends ι τ π) : OriginalData ι π D τ hp := by
  obtain ⟨τ₀,_,hu,_,hτ,_⟩ := hD.2.2
  have he' := hu τ he
  subst τ
  have hg := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hi
  have e : polynomialInBasis F D.basis = PlaneGradient.total D.f := D.sum_eq
  have hs : Degeneracy.Isolated (PlaneGradient.total D.f) := by
    rw [← e]
    exact (PlaneGradient.isolated_in_basis_iff F D.basis).mpr hg
  have h := BlockHessian.homogeneous_in_basis hF D.basis
  have hr := BondalRatio.adapted_kernel ι hF hi D.basis h
  have hc := Bondal.comparison ι hF hi D.tensor D.basis D.f D.block D.sum_eq τ₀ hτ π he h
  obtain ⟨h₁,h₂⟩ := adapt h hp e
  have ha (r : ℕ) := (hc r).2.1.trans (h₂ r)
  have hz (r : ℕ) := (hc r).2.2.1.trans (congrArg₂ (· ⊔ ·) h₁ (h₂ r))
  have hpre (r : ℕ) := support_of_intersection ι (powerIdeal π r) (hc r).1
  have hamb (r : ℕ) : ((powerIdeal τ₀ r).support : Set (ProjectiveAmbient (n+1))) =
      (ambientIso D.basis).inv ⁻¹' rankSupport hp r := by
    rw [support_of_image _ _ (ha r),support_eq]
  refine ⟨data hp hs,hr.trans h₁,ha,hz,fun r => (hc r).1,hamb,?_,hpre,
    splitsOver_of_image _ _ _ (ha 0) (ambient_splits hp),
    splitsOver_of_image _ _ _ (hz 0) (restricted_splits hp)⟩
  intro r
  rw [hpre,hamb]
  rfl

include hne hD in
/-- For any chosen normal display satisfying the smooth-plane hypothesis
the unique ambient extension realizes both support formulas. -/
theorem original :
    ∃! t : AlgebraicBivector (ambientProjection (n+1)), Extends ι t π ∧
      (∀ t', Extends ι t' π → t' = t) ∧ BivectorSatisfiesJacobi _ t ∧
      OriginalData ι π D t hp := by
  obtain ⟨t,he,hu,hj,_⟩ := hD.2.2
  exact ⟨t,⟨he,hu,hj,original_of_extension ι π D t hp hne hF hi hD he⟩,
    fun t' h => hu t' h.1⟩

end NcCubic.Paper.DegeneracySupport

namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry MvPolynomial Geometry.CotangentCoordinates
open CriticalCover (SmoothPlanes)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Start with any nonzero Poisson bivector on the original smooth
cubic. The normal display and unique extension exist before imposing
the additional smooth-plane hypothesis of pg-deg-support. -/
theorem support_original (n : ℕ) (hn : 3 ≤ n) (Z : Scheme)
    (ι : Z ⟶ ProjectiveAmbient (n+1)) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (F : CubicPolynomial (n+2)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))) (hπ : π ≠ 0)
    (hj : BivectorSatisfiesJacobi _ π) :
    ∃ D : BlockData F, NormalDisplay ι F hF hi π D ∧
      ∃! τ : AlgebraicBivector (ambientProjection (n+1)), Extends ι τ π ∧
        (∀ τ', Extends ι τ' π → τ' = τ) ∧ BivectorSatisfiesJacobi _ τ ∧
        ∀ hp : SmoothPlanes D.f, DegeneracySupport.OriginalData ι π D τ hp := by
  obtain ⟨D,hD⟩ := (normal (n+1) (by omega) Z ι F hne hF hi).1 π hπ hj
  obtain ⟨τ,he,hu,hτ,_⟩ := hD.2.2
  exact ⟨D,hD,τ,⟨he,hu,hτ,fun hp =>
    DegeneracySupport.original_of_extension ι π D τ hp hne hF hi hD he⟩,fun t ht => hu t ht.1⟩

end NcCubic.Paper
