/- Compare the two actual ideals with the adapted equations.
No choice of generators on an arbitrary affine open enters the result. -/
module
public import NcCubic.PaperBondalCriterion
public import NcCubic.PaperBondalRestriction
public import NcCubic.PaperBondalRatio
public import NcCubic.PaperBondalKernel
public import NcCubic.PaperBondalTransport
public import NcCubic.PaperJacobiExtraction

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial BlockRank JacobianBlocks
open Degeneracy CotangentCoordinates Fibres.Weighted.Coordinates
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 220000

variable {n k m : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient (n+1)) [IsClosedImmersion ι]
    {F : CubicPolynomial (n+2)} (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (P : Trivector (n+2)) (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
    (f : Potentials k m) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ t, part f t)
    (τ : AlgebraicBivector (ambientProjection (n+1)))
    (hτ : algebraicBivectorBracket _ τ = contractionProjectiveBracket F P hF)
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))) (he : Extends ι τ π)
    (h : (polynomialInBasis F b).IsHomogeneous 3)

include hP hsum hτ in
theorem ambient_table :
    RatioTable (Z := ProjectiveAmbient (n+1)) (g := ambientProjection (n+1))
      (k := k) (m := m) (ambientIso b).inv τ f := by
  intro a
  constructor
  · exact BondalRatio.bracket_C b τ a
  · exact BondalRatio.bracket_X F hF P b f hP hsum τ hτ a

include he in
theorem restricted_table
    (ht : RatioTable (k := k) (m := m) (g := ambientProjection (n+1)) (ambientIso b).inv τ f) :
    RatioTable (k := k) (m := m) (ι ≫ (ambientIso b).inv) π f := by
  intro a
  let U := BondalRatio.pull b a
  let q := BondalRatio.q b a
  have e := bracket_pullback_of_extension ι τ π he U
  constructor
  · intro c t
    obtain ⟨v,rfl⟩ := ι.app_surjective U (BondalRatio.pull_affine b a) t
    exact (e (q (C c)) v).symm.trans
      ((congrArg (ι.app U).hom ((ht a).1 c v)).trans (map_zero _))
  · intro i l
    exact (e (q (X i)) (q (X l))).symm.trans (congrArg (ι.app U).hom ((ht a).2 i l))

/-- The three closed images are compared as ideal sheaves, including
the intersection formula in the *original* projective space. -/
def Comparison : Prop :=
  ∀ j : ℕ,
    ((powerIdeal π j).subschemeι ≫ ι).ker = ι.ker ⊔ powerIdeal τ j ∧
    ((powerIdeal τ j).subschemeι ≫ (ambientIso b).inv).ker = ambientIdeal h (j+1) ∧
    ((powerIdeal π j).subschemeι ≫ ι ≫ (ambientIso b).inv).ker = Join.rankIdeal h j ∧
    ∃! e : (powerIdeal π j).subscheme ≅ (Join.rankIdeal h j).subscheme,
      e.hom ≫ (Join.rankIdeal h j).subschemeι =
        (powerIdeal π j).subschemeι ≫ ι ≫ (ambientIso b).inv

include hi hP hsum hτ he in
theorem comparison : Comparison (F := F) ι b τ π h := by
  have ht := ambient_table hF P b f hP hsum τ hτ
  have hu := restricted_table ι b f τ π he ht
  have hr := BondalRatio.adapted_kernel ι hF hi b h
  intro j
  have ha := image_formula (k := k) (m := m) (ambientIso b).inv τ h hsum ht j
  rw [Scheme.Hom.ker_eq_bot_of_isIso (ambientIso b).inv, bot_sup_eq] at ha
  have hx := image_formula (k := k) (m := m) (ι ≫ (ambientIso b).inv) π h hsum hu j
  rw [hr] at hx
  exact ⟨power_intersection ι τ π (bracket_pullback_of_extension ι τ π he) j,
    ha,hx,powerIso_exists _ _ _ _ hx⟩

end NcCubic.Paper.Bondal
