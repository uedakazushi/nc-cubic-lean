/- Nonempty dense domains, and the first-integral morphism at
every complex point of the cubic in block coordinates. -/
module
public import NcCubic.PaperFibresFactor
public import NcCubic.PaperFibres
public import NcCubic.PaperFibresDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare (mapHom_base_asHomogeneousIdeal)
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000

variable {k m n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}
variable (hf : ∀ s, (f s).IsHomogeneous 3)

theorem cubic_point {x : Space (k+1) m} (hx : x ≠ 0) (hF : F.IsHomogeneous 3) :
    sourcePoint x hx ∈ Set.range (Join.inclusion (cubicIdeal F)) ↔ eval x F = 0 := by
  rw [Join.image_iff,cubicIdeal_eq hF,Ideal.span_singleton_le_iff_mem]
  exact mem_sourcePoint hF

theorem cubic_domain_iff {x : Space (k+1) m} {hx : x ≠ 0} {u : cubic F}
    (hu : Join.inclusion (cubicIdeal F) u = sourcePoint x hx) :
    u ∈ cubicDomain F hf ↔ values (truncated f) x ≠ 0 := by
  rw [← domain_iff (truncated f) (weight_truncated hf) x hx,← hu]
  erw [cubicDomain,domain,mem_mapDomain_iff,mem_mapDomain_iff]
  rfl

theorem cubic_realizes {x : Space (k+1) m} {hx : x ≠ 0} {u : cubic F}
    (hu : Join.inclusion (cubicIdeal F) u = sourcePoint x hx)
    (z : WeightedSpace k m) :
    projectiveMap (truncated f) (weight_truncated hf) (Projectivization.mk ℂ x hx) = some z ↔
      ∃ h : u ∈ cubicDomain F hf, cubicMap F hf ⟨u,h⟩ = (closedEquiv k m z).val := by
  refine (represents (truncated f) (weight_truncated hf) x hx z).trans ?_
  have hi : sourcePoint x hx ∈ domain (truncated f) (weight_truncated hf) ↔ u ∈ cubicDomain F hf :=
    (domain_iff _ _ _ _).trans (cubic_domain_iff hf hu).symm
  have he (h : sourcePoint x hx ∈ domain (truncated f) (weight_truncated hf)) :
      integralMap (truncated f) (weight_truncated hf) ⟨sourcePoint x hx,h⟩ =
        cubicMap F hf ⟨u,hi.mp h⟩ := by
    apply ProjectiveSpectrum.ext
    refine (mapHom_base_asHomogeneousIdeal _ _ (gradedMap (truncated f) (weight_truncated hf))
      ⟨sourcePoint x hx,h⟩).trans ?_
    refine Eq.trans ?_ (mapHom_base_asHomogeneousIdeal _ _ (onCubic F hf) ⟨u,hi.mp h⟩).symm
    change (sourcePoint x hx).asHomogeneousIdeal.comap _ = u.asHomogeneousIdeal.comap _
    rw [← hu]
    rfl
  exact ⟨fun ⟨h,e⟩ => ⟨hi.mp h,(he h).symm.trans e⟩,
    fun ⟨h,e⟩ => ⟨hi.mpr h,(he (hi.mpr h)).trans e⟩⟩

theorem dense_mapDomain {A : Type} [CommRing A] [IsDomain A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (φ : grading k m →+*ᵍ 𝒜)
    (i : Base k m) (hi : φ (X i) ≠ 0) :
    Dense (mapDomain _ _ φ : Set (AlgebraicGeometry.Proj 𝒜)) := by
  have hw : X i ∈ grading k m (weight i) := isWeightedHomogeneous_X _ _ _
  let p : ProjectiveSpectrum 𝒜 :=
    ⟨⊥,by simpa using (inferInstance : (⊥ : Ideal A).IsPrime),fun h =>
      hi (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (weight_pos i) (φ.map_mem hw)))⟩
  have hp : p ∈ mapDomain _ _ φ :=
    (mem_mapDomain_iff _ _ φ p).mpr ⟨_,X i,weight_pos i,hw,hi⟩
  intro x
  exact closure_mono (Set.singleton_subset_iff.mpr hp)
    ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 p x).mp
      (show p.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le))


theorem dense_domains (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hi : FirstIntegrals n F f hf) :
    Dense (domain (system f) (weight_system hf) : Set (ambient (k+1) m)) ∧
    Dense (cubicDomain F hf : Set (cubic F)) := by
  constructor
  · obtain ⟨_,_,⟨B⟩⟩ := hi.ambient.existence
    obtain ⟨_,_,_,⟨x,hx,h⟩,hreg,_⟩ := (hi.ambientChart _ B).2.1
    apply dense_mapDomain _ B.pivot
    change aeval (system f) (X B.pivot) ≠ 0
    rw [aeval_X]
    exact fun he => (hreg x hx h).2.2 (by rw [he,map_zero])
  · obtain ⟨_,_,⟨B⟩⟩ := hi.restricted.existence
    obtain ⟨_,_,_,⟨x,hx,h⟩,hreg,_⟩ := (hi.cubicChart _ B).2.1
    have : (cubicIdeal F).toIdeal.IsPrime :=
      (cubicIdeal_eq hF).symm ▸ (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    apply dense_mapDomain _ B.pivot
    change Ideal.Quotient.mk (cubicIdeal F).toIdeal (aeval (truncated f) (X B.pivot)) ≠ 0
    rw [aeval_X,Ne,Ideal.Quotient.eq_zero_iff_mem,cubicIdeal_eq hF,Ideal.mem_span_singleton]
    rintro ⟨a,ha⟩
    exact (hreg x hx h).2.2 (by rw [ha,map_mul,hx,zero_mul])

theorem dimensions (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1)+m) :
    topologicalKrullDim (scheme (k+1) m) = ↑(m+k) ∧
    topologicalKrullDim (scheme k m) = ↑(n-2*(k+1)) :=
  ⟨dimension (by omega),dimension (by omega)⟩

end NcCubic.Paper.Fibres.Weighted
