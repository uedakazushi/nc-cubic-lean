/- Maximality among connected analytic integral immersions, including
immersions which are not embedded with the subspace topology. -/
module
public import NcCubic.PaperIntegralsRank
public import NcCubic.PaperIntegralsConstant

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module
variable {k m : ℕ}

/-- A local analytic parametrization with values tangent to the distribution.
Only the continuity of the parameter on the source is used. This includes
ordinary analytic integral immersions with any choice of local chart. -/
inductive TangentialAt {A : Type} [TopologicalSpace A] (F : Poly k m) (u : A → Point k m)
    (a : A) : Prop
  | chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (g : E → Space k m) (t : A → E) (ht : ContinuousAt t a)
      (hg : AnalyticAt ℂ g (t a))
      (hl : ∀ᶠ y in 𝓝 a, ∃ h : g (t y) ≠ 0, Projectivization.mk ℂ (g (t y)) h = u y)
      (hd : ∀ᶠ z in 𝓝 (t a), ∀ v,
        (ℂ ∙ g z).mkQ (fderiv ℂ g z v) ∈ (ambientSharp F (g z)).range)

/-- Connected integral manifolds have constant rank. We prove maximality
even for the larger class of continuous images with such local lifts and
constant rank, without imposing immersivity or local injectivity. -/
def Maximal (F : Poly k m) (S : Set (Point k m)) : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [ConnectedSpace A] (u : A → Point k m),
    Continuous u → (∀ a b, rankAt F (u a) = rankAt F (u b)) →
    (∀ a, TangentialAt F u a) → ∀ a, u a ∈ S → Set.range u ⊆ S

theorem TangentialAt.constant {A : Type} [TopologicalSpace A] {u : A → Point k m} {a : A}
    {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3) (hk : 0 < k)
    (h : TangentialAt F u a) (hr : rankAt F (u a) = 2*k) :
    ∀ᶠ y in 𝓝 a, projectiveMap (system f) (weight_system hf) (u y) =
      projectiveMap (system f) (weight_system hf) (u a) := by
  cases h with
  | chart g t ht hg hl hd =>
    obtain ⟨hz,he⟩ := hl.self_of_nhds
    rw [← he,rankAt_mk hF] at hr
    have hv := ((regular_iff hsum hf _).mp ((rank_iff_regular hk hz).mp hr)).2
    filter_upwards [hl,ht.eventually (locally_constant_on_lift hsum hf hg hz hv hd)]
      with y hy hv'
    obtain ⟨h0,hy⟩ := hy
    rw [← hy,← he]
    exact hv'

theorem maximal_component {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hk : 0 < k) (b : WeightedSpace k m) (p : Point k m) :
    Maximal F (connectedComponentIn (ambientFibre F f hf b) p) := by
  intro A _ _ u hu hr ht a ha
  obtain ⟨hmap,hrk⟩ := connectedComponentIn_subset _ _ ha
  have hr' (y : A) : rankAt F (u y) = 2*k := (hr y a).trans hrk
  have hloc : IsLocallyConstant (projectiveMap (system f) (weight_system hf) ∘ u) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun y =>
      (ht y).constant hsum hf hF hk (hr' y)
  rw [connectedComponentIn_eq ha]
  apply (isPreconnected_range hu).subset_connectedComponentIn (Set.mem_range_self a)
  rintro _ ⟨y,rfl⟩
  exact ⟨(hloc.apply_eq_of_preconnectedSpace y a).trans hmap,hr' y⟩

end NcCubic.Paper.Integrals
