/- A-v66, Theorem pg-fermat-relative-count (1). -/
module
public import NcCubic.PaperFermatProductPoints
public import NcCubic.PaperFermatCounting

@[expose] public noncomputable section
namespace NcCubic.Paper
open Fermat Geometry MvPolynomial AlgebraicGeometry JacobiEquations
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

universe u v w

/-- Actual fixed self-bracket scheme. Its reduced irreducible
components are the products of the indicated affine Grassmann cones.
Here the product universal property is over all commutative test algebras.
The given principal open in each component has dense complex points, all
of generic Poisson rank twice the number of parts. -/
def FermatSchemeStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
  let N := n+2
  let hN : 5 ≤ N := by omega
  (cubic N).IsHomogeneous 3 ∧ cubic N ≠ 0 ∧
  ProjectiveSpectrum.Proj.idealOfClosedSubscheme (homogeneousSubmodule (Fin N) ℂ)
    (inclusion n) = Ideal.span {cubic N} ∧
  Smooth (structureMap n) ∧ topologicalKrullDim (variety n) = n ∧
  (∀ P, HasStandardRepresentative (inclusion n) (cubic N) (homogeneous N)
    (cubicIdeal n) (realize hn P) P) ∧
  JacobiRestriction.Quadratic (structureMap n) (realize hn) ∧
  JacobiRestriction.bivectorIdeal (structureMap n) (realize hn) = poissonIdeal N ∧
  (∀ P, BivectorSatisfiesJacobi (structureMap n) (realize hn P) ↔
    ∃! x : Fixed N →ₐ[ℂ] ℂ, tensor x = P) ∧
  (poissonIdeal N).radical = ⨅ ρ : Partition N, coneIdeal ρ ∧
  minimalPrimes (Fixed N) = Set.range (component hN) ∧
  Function.Bijective (componentEquiv hN) ∧
  tensor (zeroPoint hN) = 0 ∧
  Function.Bijective (puncturedEquiv hN) ∧
  Nat.card (irreducibleComponents (PrimeSpectrum (Fixed N))) =
    ∑ k ∈ Finset.Icc 1 (N/3), restrictedStirling N k ∧
  Nat.card (irreducibleComponents (punctured hN)) =
    ∑ k ∈ Finset.Icc 1 (N/3), restrictedStirling N k ∧
  ∀ ρ : Partition N,
  (componentEquiv hN ρ).val = locus hN ρ ∧
  (puncturedEquiv hN ρ).val = Subtype.val ⁻¹' locus hN ρ ∧
  (component hN ρ).IsPrime ∧
  complexPoint (zeroPoint hN) ∈ locus hN ρ ∧
  (∀ B, (grassmannIdeal ρ B).IsPrime) ∧
  (∀ (K : Type w) [Field K] [Algebra ℂ K] (x : Param N →ₐ[ℂ] K) (B : Part ρ),
    grassmannIdeal ρ B ≤ RingHom.ker x.toRingHom ↔
      ∃ v : Frame N K, (∀ a, v a ∈ coordinateSpace ρ B K) ∧
        parametersEquiv N ℂ K x = exteriorPower.ιMulti K 3 v) ∧
  (∀ (R : Type u) [CommRing R] [Algebra ℂ R],
    Function.Bijective (asProduct (R := R) hN ρ) ∧
    (∀ (S : Type v) [CommRing S] [Algebra ℂ S] (g : R →ₐ[ℂ] S) (y : Reduced hN ρ →ₐ[ℂ] R),
      asProduct hN ρ (g.comp y) = fun B => g.comp (asProduct hN ρ y B)) ∧
    (∀ (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) p,
      (asProduct hN ρ).symm x (reduce hN ρ (fixedQuotient N p)) =
        pointSum (fun B => (x B).comp (grassmannQuotient ρ B)) p)) ∧
  topologicalKrullDim (locus hN ρ) = ((3*N - 8*count ρ : ℕ) : WithBot ℕ∞) ∧
  closure (bigCell hN ρ) = locus hN ρ ∧
  closure (complexPoint '' {x | complexPoint x ∈ bigCell hN ρ}) = locus hN ρ ∧
  ∀ x : Fixed N →ₐ[ℂ] ℂ, complexPoint x ∈ bigCell hN ρ →
    Rank ρ (tensor x) (algebraicBivectorBracket (structureMap n) (realize hn (tensor x)))

theorem fermatScheme : FermatSchemeStatement.{u,v,w} := by
  intro n hn
  let hN : 5 ≤ n+2 := by omega
  exact ⟨homogeneous _,cubic_ne (by omega),cubicIdeal n,variety_smooth n,variety_dimension n,
    realize_standard hn,JacobiRestriction.quadratic (inclusion n) (cubic _) (homogeneous _)
      (cubicIdeal n) (realize hn) (realize_standard hn),
    fixed_ideal hn,realizes_all hn,radical_poisson hN,minimal_eq hN,
    (componentEquiv hN).bijective,tensor_zeroPoint hN,(puncturedEquiv hN).bijective,
    components_count hN,punctured_count hN,fun ρ =>
      ⟨rfl,rfl,inferInstance,zero_mem hN ρ,fun _ => inferInstance,
        fun _ _ _ x B => grassmann_iff ρ B x,
        fun R _ _ => ⟨(asProduct (R := R) hN ρ).bijective,
          fun _ _ _ => asProduct_natural hN ρ,asProduct_add hN ρ⟩,
        component_dimension hN ρ,dense_bigCell hN ρ,dense_complex hN ρ,rank_at hn ρ⟩⟩

end NcCubic.Paper
