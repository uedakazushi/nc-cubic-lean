/- A-v66, rem:pg-zero-restriction-leaf. Compute the closure ideal by
saturation at the distinguished parameter t, followed by selection of a
minimal prime. Both the analytic component and the ambient homogeneous
ideal are tracked. -/
module
public import NcCubic.PaperFamilyResidualHeight
public import NcCubic.PaperFamilyResidualContinuation
public import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Closure Integrals Join AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {A : Type} [CommRing A]

/-- Contract the ideal from the localization where t is invertible. -/
def saturate (I : Ideal A) (t : A) : Ideal A :=
  Ideal.comap (algebraMap A (Localization.Away t)) (I.map (algebraMap A (Localization.Away t)))

theorem mem_saturate (I : Ideal A) (t p : A) :
    p ∈ saturate I t ↔ ∃ n : ℕ, t^n * p ∈ I := by
  rw [saturate,Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t)]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff s t).mp hs
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨t^n,Submonoid.pow_mem _ (Submonoid.mem_powers t) n,h⟩

theorem minimal_saturated {I P : Ideal A} (hP : P ∈ I.minimalPrimes) {t : A} (ht : t ∉ P) :
    P ∈ (saturate I t).minimalPrimes := by
  have hI : I ≤ saturate I t := fun p hp => (mem_saturate I t p).mpr ⟨0,by simpa⟩
  refine ⟨⟨hP.1.1,?_⟩,fun J hJ => hP.2 ⟨hJ.1,hI.trans hJ.2⟩⟩
  intro p hp
  obtain ⟨n,hn⟩ := (mem_saturate I t p).mp hp
  exact (hP.1.1.mem_or_mem (hP.1.2 hn)).resolve_left
    (fun h => ht (hP.1.1.mem_of_pow_mem _ h))

end

variable {k m : ℕ}

theorem upper {σ : Type} [Finite σ] (p : Fin k → RingOf σ) {J : Ideal (RingOf σ)}
    (hJ : J ∈ (Ideal.span (Set.range p)).minimalPrimes) : J.height ≤ (k : ℕ∞) := by
  classical
  have h : (↑(Finset.univ.image p) : Set (RingOf σ)) = Set.range p := by simp
  rw [← h] at hJ
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hJ).trans ?_
  exact_mod_cast (show (Finset.univ.image p).card ≤ k from
    Finset.card_image_le.trans (by simp))

theorem projective_dimension (I : GrIdeal (BlockIndex k 1)) [I.toIdeal.IsPrime]
    (h : I.toIdeal.height = (k : ℕ∞)) :
    IsIntegral (Join.scheme I) ∧ topologicalKrullDim (Join.scheme I) = ↑(2*k) := by
  have hcard : Nat.card (BlockIndex k 1) = 2*k+1+k := by
    simp [BlockIndex]
    omega
  have hlt : I.toIdeal.height < (Nat.card (BlockIndex k 1) : ℕ∞) := by
    rw [h,hcard]
    exact_mod_cast (show k < 2*k+1+k by omega)
  have hdim : ringKrullDim (RingOf (BlockIndex k 1) ⧸ I.toIdeal) = ↑(2*k+1) := by
    apply eq_nat_of_add_eq (m := k)
    have he := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim
      ℂ (RingOf (BlockIndex k 1)) I.toIdeal h
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial,hcard] at he
    simpa using he
  have hv (a : BlockIndex k 1) : X a - 1 ∉ I.toIdeal := by
    intro hx
    have h0 := homogeneousComponent_mem_of_mem I.isHomogeneous hx 0
    rw [homogeneousComponent_zero,coeff_sub,coeff_X,coeff_one] at h0
    simp at h0
    exact (inferInstance : I.toIdeal.IsPrime).ne_top
      (I.toIdeal.eq_top_of_isUnit_mem h0 (isUnit_one.neg))
  exact ⟨Join.integral I hlt, Join.proj_dimension I hdim hv hlt⟩

def fibreIdeal (f : Potentials (k+1) (m+1)) (x : Space (k+1) (m+1)) :=
  Ideal.span (Set.range (centerEquations f (centerRatios x) (ratios f x)))

/-- The irreducible component of the saturation selected by the leaf. -/
structure Component (f : Potentials (k+1) (m+1)) (x : Space (k+1) (m+1))
    (S : Set (Point (k+1) (m+1))) (I : GrIdeal (BlockIndex (k+1) 1)) : Prop where
  normalized : centerRatios x 0 = 1
  linearSpace : coneOver S ⊆ (linear (k+1) (centerRatios x)).range
  minimal : I.toIdeal ∈ (fibreIdeal f x).minimalPrimes
  saturated : I.toIdeal ∈ (saturate (fibreIdeal f x) (X (.inr 0))).minimalPrimes
  away : X (.inr 0) ∉ I.toIdeal
  height : I.toIdeal.height = ↑(k+1 : ℕ)
  integral : IsIntegral (Join.scheme I)
  dimension : topologicalKrullDim (Join.scheme I) = ↑(2*(k+1))
  embedding : IsClosedImmersion (Join.inclusion I ≫ Closure.embedding
    (linear (k+1) (centerRatios x)) (linear_injective _ normalized))
  reducedIdeal : vanishingIdeal ℂ (linear (k+1) (centerRatios x) ⁻¹' coneOver S) = I.toIdeal
  ambientIdeal : vanishingIdeal ℂ (coneOver S) =
    Ideal.comap (pull (linear (k+1) (centerRatios x))) I.toIdeal

variable {F : Poly (k+1) (m+1)} {f : Potentials (k+1) (m+1)}
  {S : Set (Point (k+1) (m+1))} {x : Space (k+1) (m+1)}

theorem homogeneous (hf : ∀ s, (f s).IsHomogeneous 3) (x : Space (k+1) (m+1)) :
    (fibreIdeal f x).IsHomogeneous (homogeneousSubmodule _ ℂ) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨s,rfl⟩
  have hs : (pull (linear (k+1) (centerRatios x)) (part f s)).IsHomogeneous 3 :=
    (gradedPull _).map_mem
      (show part f s ∈ homogeneousSubmodule _ ℂ 3 from (hf s).rename_isHomogeneous)
  have ht : ((X (.inr 0) : Poly (k+1) 1)^3).IsHomogeneous 3 := by
    simpa using (isHomogeneous_X ℂ (Sum.inr (0 : Fin 1) : BlockIndex (k+1) 1)).pow 3
  exact ⟨3,(mem_homogeneousSubmodule _ _).mpr (hs.sub (ht.C_mul _))⟩

theorem selected (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hs : SymplecticLeaf F f S)
    (hx : x ∈ coneOver S) (hx0 : x (.inr 0) ≠ 0) :
    ∃ I, Component f x S I := by
  let c := centerRatios x
  let d := ratios f x
  let L := linear (k+1) c
  let V := vanishingIdeal ℂ (L ⁻¹' coneOver S)
  have h1 : c 0 = 1 := div_self hx0
  have hL := linear_injective (k+1) h1
  have hfix := fixed_leaf hsum hf hF (Nat.succ_pos _) hs hx
  have hlin : coneOver S ⊆ L.range := by
    intro y hy
    obtain ⟨a,_,ha,_⟩ := hfix y hy
    apply linear_range
    intro j
    rw [ha,ha]
    unfold c centerRatios
    field_simp
  have hV : fibreIdeal f x ≤ V := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    change linear (k+1) c y ∈ coneOver S at hy
    obtain ⟨a,_,ha,he⟩ := hfix _ hy
    have ht := ha 0
    rw [linear_center,h1,one_mul] at ht
    rw [aeval_eq_eval,center_eval,he,ht]
    simp only [ratios,pivot,Log.system,Sum.elim_inl,eval_X,Nat.succ_ne_zero,↓reduceIte]
    field_simp
    ring
  obtain ⟨J,hJ,hIJ,hJV⟩ := intermediate hs L hL hlin (homogeneous hf x) hV
  obtain ⟨P,hP,hPJ⟩ := Ideal.exists_minimalPrimes_le hIJ
  have hprime := hP.1.1
  have hPV : P ≤ V := hPJ.trans hJV
  obtain ⟨y,hy⟩ := hlin hx
  have heval (p : Poly (k+1) 1) (hp : p ∈ P) : eval y p = 0 := by
    have hym : L y ∈ coneOver S := hy.symm ▸ hx
    simpa only [aeval_eq_eval] using mem_vanishingIdeal_iff.mp (hPV hp) _ hym
  have hgrad : ∀ s, grad F (linear (k+1) c y) s ≠ 0 := by
    change ∀ s, grad F (L y) s ≠ 0
    rw [hy]
    obtain ⟨hx,hxs⟩ := hx
    exact (hs.charts x hx hxs).2.1.1
  have hht : P.height = ↑(k+1 : ℕ) :=
    le_antisymm (upper _ hP) (height_lower P c d hsum
      (fun s => hP.1.2 (Ideal.subset_span (Set.mem_range_self s))) y heval hgrad)
  have haway : X (.inr 0) ∉ P := by
    intro ht
    have he := heval _ ht
    rw [eval_X] at he
    apply hx0
    change linear (k+1) c y = x at hy
    rw [← hy,linear_center,he,mul_zero]
  have hdim : P.height + ↑(2*(k+1)+1 : ℕ) = (Nat.card (BlockIndex (k+1) 1) : ℕ∞) := by
    rw [hht]
    norm_cast
    simp [BlockIndex]
    omega
  have hVP : V = P := leaf_dense hs L hL hlin hprime hPV hdim
  have he : J.toIdeal = P := le_antisymm (hJV.trans hVP.le) hPJ
  have hVP' : V = J.toIdeal := hVP.trans he.symm
  have hht' : J.toIdeal.height = ↑(k+1 : ℕ) := by rw [he,hht]
  obtain ⟨hint,hdim'⟩ := projective_dimension J hht'
  exact ⟨J,h1,hlin,he.symm ▸ hP,he.symm ▸ minimal_saturated hP haway,
    he.symm ▸ haway,hht',hint,hdim',inferInstance,hVP',
    (vanishing_pull _ _ hlin).trans (congrArg (Ideal.comap (pull L)) hVP')⟩

end NcCubic.Paper.Residual
