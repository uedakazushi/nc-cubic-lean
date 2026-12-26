/- Comparison with the ambient homogeneous ideal. The parametrized linear
subspace gives a closed immersion of projective schemes, and pulling back
an arbitrary ambient polynomial detects membership in the ideal of the
leaf closure. -/
module
public import NcCubic.PaperClosureCone
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial CategoryTheory AlgebraicGeometry
open BlockRank Integrals Join
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ τ : Type} [Fintype σ] [Fintype τ]
variable (L : (σ → ℂ) →ₗ[ℂ] (τ → ℂ))

def pull : RingOf τ →ₐ[ℂ] RingOf σ :=
  aeval (fun i => linearPolynomial ((LinearMap.proj i).comp L))

omit [Fintype τ] in
theorem eval_pull (x : σ → ℂ) (p : RingOf τ) : eval x (pull L p) = eval (L x) p := by
  have he : (aeval x).comp (pull L) = aeval (L x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,pull,aeval_X,aeval_eq_eval,eval_linearPolynomial,aeval_X]
    rfl
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun he p

theorem pull_surjective (hL : Function.Injective L) : Function.Surjective (pull L) := by
  obtain ⟨R,hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  intro p
  refine ⟨pull R p,?_⟩
  apply MvPolynomial.funext
  intro x
  rw [eval_pull,eval_pull,show R (L x) = x from DFunLike.congr_fun hR x]

def gradedPull : homogeneousSubmodule τ ℂ →+*ᵍ homogeneousSubmodule σ ℂ where
  toRingHom := (pull L).toRingHom
  map_mem := by
    intro d p hp
    have he := IsHomogeneous.aeval hp (fun i => linearPolynomial ((LinearMap.proj i).comp L))
      (fun _ => linearPolynomial_homogeneous _)
    rw [one_mul] at he
    exact he

def embedding (hL : Function.Injective L) :
    AlgebraicGeometry.Proj (homogeneousSubmodule σ ℂ) ⟶ AlgebraicGeometry.Proj (homogeneousSubmodule τ ℂ) :=
  Proj.map (gradedPull L) (Proj.irrelevant_le_map_of_surjective _ (pull_surjective L hL))

instance embedding_closed (hL : Function.Injective L) : IsClosedImmersion (embedding L hL) :=
  Proj.isClosedImmersion_map_of_surjective' (gradedPull L) (pull_surjective L hL)

omit [Fintype τ] in
theorem vanishing_pull (Z : Set (τ → ℂ)) (hz : Z ⊆ L.range) :
    vanishingIdeal ℂ Z = Ideal.comap (pull L) (vanishingIdeal ℂ (L ⁻¹' Z)) := by
  ext p
  rw [Ideal.mem_comap,mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
  simp only [aeval_eq_eval,eval_pull]
  constructor
  · exact fun h x hx => h _ hx
  · intro h y hy
    obtain ⟨x,rfl⟩ := hz hy
    exact h x hy

variable {k m n : ℕ}

/-- The defining ideal of the Zariski closure is computed on *all*
nonzero lifts of the individual leaf. This is independent of a choice
of representatives of its projective points. -/
structure ClosureIn (S : Set (Point k m)) (L : (σ → ℂ) →ₗ[ℂ] Space k m)
    (g : Fin n → RingOf σ) (I : GrIdeal σ) : Prop where
  injection : Function.Injective L
  linear : coneOver S ⊆ L.range
  scheme : CompleteIntersection g I (2*k)
  embedded : IsClosedImmersion (Join.inclusion I ≫ embedding L injection)
  reducedIdeal : vanishingIdeal ℂ (L ⁻¹' coneOver S) = I.toIdeal
  ambientIdeal : vanishingIdeal ℂ (coneOver S) = Ideal.comap (pull L) I.toIdeal

theorem closure_in {F : Poly k m} {f : Potentials k m} {S : Set (Point k m)}
    (hs : SymplecticLeaf F f S) {L : (σ → ℂ) →ₗ[ℂ] Space k m} (hL : Function.Injective L)
    (hlin : coneOver S ⊆ L.range) {g : Fin n → RingOf σ} {r : RingOf σ}
    (h : AtInfinity g r) (hd : Nat.card σ = 2*k+n+1)
    (he : ∀ y, L y ∈ coneOver S → ∀ i, eval y (g i) = 0) :
    ClosureIn S L g h.ideal := by
  have hsub : h.ideal.toIdeal ≤ vanishingIdeal ℂ (L ⁻¹' coneOver S) := by
    rw [h.ideal_eq]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    exact fun y hy => by rw [aeval_eq_eval]; exact he y hy i
  have hdim : h.ideal.toIdeal.height + ↑(2*k+1) = (Nat.card σ : ℕ∞) := by
    rw [h.ideal_height,hd]
    exact_mod_cast (by omega : n + (2*k+1) = 2*k+n+1)
  have hi := leaf_dense hs L hL hlin h.ideal_prime hsub hdim
  exact ⟨hL,hlin,h.complete hd,inferInstance,hi,(vanishing_pull L _ hlin).trans (by rw [hi])⟩

end NcCubic.Paper.Closure
