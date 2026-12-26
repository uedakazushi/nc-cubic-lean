/- A-v66, Theorem ne:main. -/
module

public import NcCubic.PaperNonellipticBivector
public import NcCubic.PaperNonellipticQuadrics
public import NcCubic.PaperNonellipticLocus
public import NcCubic.PaperNonellipticDualPoints

@[expose] public noncomputable section
namespace NcCubic.Paper
open Nonelliptic Geometry CanonicalHypersurface MvPolynomial AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

/-- The nodal and cuspidal examples, in the canonical hypersurfaces
with their full affine schemes of global Poisson bivectors. The actual
component is identified by its prime ideal and its map from the plane.
All dual-number points and the full self-bracket ideal are included. -/
def NonellipticStatement : Prop :=
  Function.Bijective tensor ∧ Module.finrank ℂ L = 2 ∧
  (∀ P, P ∈ L ↔ ∃ w, member w = P) ∧
  (∀ w, tensor (planeMap w) = member w) ∧ tensor v₀ = P₀ ∧
  Prime fermat ∧ Smooth (embedding fermat fermat_homogeneous ≫ projToSpecCoeff ℂ 2) ∧
  (¬Associated (X 0 : CubicPolynomial 2) (X 1) ∧ ¬ X 1 ∣ cubicPart Kind.cusp) ∧
  ∀ ε : Kind,
  (cubic ε).IsHomogeneous 3 ∧ cubic ε ≠ 0 ∧
  ProjectiveSpectrum.Proj.idealOfClosedSubscheme (homogeneousSubmodule Index ℂ)
    (inclusion ε) = Ideal.span {cubic ε} ∧
  Smooth (structureMap ε) ∧ topologicalKrullDim (variety ε) = 5 ∧
  (∀ P, HasStandardRepresentative (inclusion ε) (cubic ε) (cubic_homogeneous ε)
    (cubicIdeal ε) (realize ε P) P) ∧
  JacobiRestriction.Quadratic (structureMap ε) (realize ε) ∧
  JacobiRestriction.bivectorIdeal (structureMap ε) (realize ε) = poissonIdeal ε ∧
  (∀ v, JacobiRestriction.parameter (atPoint v) = tensor v) ∧
  (∀ Q, JacobiRestriction.compatible (structureMap ε) (realize ε P₀) (realize ε Q) ↔ Q ∈ L) ∧
  (∀ φ : Fixed ε →ₐ[ℂ] Dual, (∀ p, (φ p).fst = atSum ε p) →
    ∃! v, tensor v ∈ L ∧ coordinatesOf ε φ = atJet v) ∧
  (∀ v, (∃! φ : Fixed ε →ₐ[ℂ] Dual,
    (∀ p, (φ p).fst = atSum ε p) ∧ coordinatesOf ε φ = atJet v) ↔ tensor v ∈ L) ∧
  (∀ w p, atMember ε w (Ideal.Quotient.mk (poissonIdeal ε) p) = atPoint (planeMap w) p) ∧
  atMember ε ![1,1] = atSum ε ∧
  (∀ x, componentEquiv ε (Ideal.Quotient.mk (component ε) x) = restrict ε x) ∧
  component ε ∈ minimalPrimes (Fixed ε) ∧
  closure (active ε) = PrimeSpectrum.zeroLocus (component ε : Set (Fixed ε)) ∧
  closure (active ε) ∈ irreducibleComponents (PrimeSpectrum (Fixed ε)) ∧
  IsField (Localization.AtPrime (component ε)) ∧
  component ε ≤ sumPoint ε ∧
  (∀ I ∈ minimalPrimes (Fixed ε), I ≤ sumPoint ε → I = component ε) ∧
  (∃ D : Fixed ε, D ∉ sumPoint ε ∧ Function.Bijective (Localization.awayMapₐ (restrict ε) D)) ∧
  Algebra.IsSmoothAt ℂ (sumPoint ε) ∧
  (∀ w, BivectorSatisfiesJacobi (structureMap ε) (realize ε (member w))) ∧
  (∀ w : Fin 2 → ℂ, (∀ s, w s ≠ 0) →
    HasBlockNormalForm (cubic ε) (member w) ∧
    RankFour ε w (algebraicBivectorBracket (structureMap ε) (realize ε (member w))) ∧
    ∀ {k m : ℕ} (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace 7)),
      HasBlockTrivector (member w) b →
        k = 2 ∧ Set.range (blockSpace b) = Set.range axesPlane ∧
        ∃ s, ¬HasIsolatedGradientZero (restriction ε fun i => b (.inl (s,i)))) ∧
  (∀ s, restriction ε (axes s) = if s = 0 then singular ε else fermat) ∧
  Irreducible (singular ε) ∧
  ¬Smooth (embedding (singular ε) (singular_homogeneous ε) ≫ projToSpecCoeff ℂ 2) ∧
  (∀ v : CoordinateSpace 3, (∀ i, eval v (pderiv i (singular ε)) = 0) ↔ v 1 = 0 ∧ v 2 = 0) ∧
  localCurve ε = quadraticPart ε + cubicPart ε ∧
  homogeneousComponent 2 (localCurve ε) = quadraticPart ε ∧
  homogeneousComponent 3 (localCurve ε) = cubicPart ε

theorem nonelliptic : NonellipticStatement :=
  ⟨tensor_bijective,finrank_L,member_iff,tensor_planeMap,tensor_v₀,
    fermat_prime,fermat_smooth,tangent_factors,fun ε =>
    ⟨cubic_homogeneous ε,cubic_ne ε,cubicIdeal ε,variety_smooth ε,variety_dimension ε,
      realize_standard ε,JacobiRestriction.quadratic (inclusion ε) (cubic ε)
        (cubic_homogeneous ε) (cubicIdeal ε) (realize ε) (realize_standard ε),
      fixed_ideal ε,exterior_atPoint,mixed_tangent ε,tangent_all ε,tangent_iff ε,
      atMember_mk ε,atMember_sum ε,componentEquiv_mk ε,component_minimal ε,
      active_closure ε,active_component ε,component_generic ε,component_le_sumPoint ε,
      unique_component ε,component_open ε,smooth_sum ε,plane_poisson ε,
      fun w hw => ⟨member_normal ε w hw,member_ranks ε w hw,intrinsic_planes ε w hw⟩,
      restriction_axes ε,singular_irreducible ε,singular_not_smooth ε,singular_gradient ε,
      local_equation ε,local_components ε⟩⟩

end NcCubic.Paper
