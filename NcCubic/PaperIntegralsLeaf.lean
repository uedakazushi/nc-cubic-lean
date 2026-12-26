/- Maximal complex-analytic symplectic leaves. We use the local chart
definition, with the inverse form written on the normalized level sets. -/
module
public import NcCubic.PaperIntegralsAtlas
public import NcCubic.PaperIntegralsOverlap

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module
variable {k m : ℕ}

/-- Gluing and closedness in arbitrary analytic parameters. In the overlap
test one can precompose either lift with a coordinate change. -/
structure SymplecticAtlas (F : Poly k m) (f : Potentials k m) : Prop where
  analytic : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin k → Fin 3) (g : E → Space k m) (t : E),
    AnalyticAt ℂ g t → Valid F i (g t) →
    ∀ v, AnalyticAt ℂ (fun y => pullback (twoForm F i) g y v) t
  closed : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin k → Fin 3) (g : E → Space k m) (t : E),
    AnalyticAt ℂ g t → Valid F i (g t) →
    (∀ᶠ y in 𝓝 t, values (system f) (g y) = values (system f) (g t)) →
    extDeriv (pullback (twoForm F i) g) t = 0
  overlap : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i j : Fin k → Fin 3) (g h : E → Space k m) (t : E),
    AnalyticAt ℂ g t → AnalyticAt ℂ h t →
    g t ≠ 0 → h t ≠ 0 → RegularAt F (g t) → Valid F i (g t) → Valid F j (h t) →
    (∀ᶠ y in 𝓝 t, values (system f) (g y) = values (system f) (g t) ∧
      values (system f) (h y) = values (system f) (h t) ∧ ∃ a : ℂ, a • g y = h y) →
    pullback (twoForm F j) h t = pullback (twoForm F i) g t

theorem symplecticAtlas {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3) : SymplecticAtlas F f := by
  constructor
  · intro E _ _ i g t
    exact pullback_analytic
  · intro E _ _ i g t hg hi hc
    exact closed_pullback hsum hg hi hc
  · intro E _ _ i j g h t
    exact pullback_overlap hsum hf hF

/-- Every point has a chart modelled on a complex vector space of
dimension 2k, with derivative the inclusion followed by projection. The
form is nondegenerate there and inverts the actual ambient sharp map.
Maximality compares with arbitrary connected analytic immersions
tangent to the same distribution. -/
structure SymplecticLeaf (F : Poly k m) (f : Potentials k m) (S : Set (Point k m)) : Prop where
  connected : IsConnected S
  maximal : Maximal F S
  integral : ∀ p : S, TangentialAt F (Subtype.val : S → Point k m) p
  charts : ∀ x (hx : x ≠ 0), Projectivization.mk ℂ x hx ∈ S →
    ChartAt F f S x hx ∧ RegularAt F x ∧ finrank ℂ (Vertical f x) = 2*k ∧
    Function.Injective (toAmbient f x) ∧ (toAmbient f x).range = (ambientSharp F x).range
  forms : SymplecticAtlas F f
  inverse : ∀ x (hx : x ≠ 0), Projectivization.mk ℂ x hx ∈ S →
    (∃ i, ∀ᶠ y in 𝓝 x, Valid F i y) ∧
    ∀ i, Valid F i x → AnalyticAt ℂ (twoForm F i) x ∧
      (∀ v : Vertical f x, (∀ u : Vertical f x, twoForm F i x ![u.val,v.val] = 0) → v = 0) ∧
      ∀ (φ : Dual ℂ (ProjectiveTangent x)) (u v : Vertical f x),
        toAmbient f x u = ambientSharp F x φ → twoForm F i x ![u.val,v.val] = φ (toAmbient f x v)

theorem ambient_leaf {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hk : 0 < k) (b : WeightedSpace k m) (p : Point k m)
    (hp : p ∈ ambientFibre F f hf b) :
    SymplecticLeaf F f (connectedComponentIn (ambientFibre F f hf b) p) := by
  have hr (x : Space k m) (hx : x ≠ 0)
      (hs : Projectivization.mk ℂ x hx ∈ connectedComponentIn (ambientFibre F f hf b) p) :
      RegularAt F x := by
    have he := (connectedComponentIn_subset _ _ hs).2
    rw [rankAt_mk hF] at he
    exact (rank_iff_regular hk hx).mp he
  refine ⟨⟨⟨p,mem_connectedComponentIn hp⟩,isPreconnected_connectedComponentIn⟩,
    maximal_component hsum hf hF hk b p,?_,?_,symplecticAtlas hsum hf hF,?_⟩
  · rintro ⟨q,hq⟩
    induction q using Projectivization.ind with
    | h x hx => exact (chart_component hsum hf hF hk hx hq).tangential hx hq
  · intro x hx hs
    exact ⟨chart_component hsum hf hF hk hx hs,hr x hx hs,vertical_dimensions hsum hx (hr x hx hs)⟩
  · intro x hx hs
    obtain ⟨i,hi⟩ := exists_valid (hr x hx hs)
    exact ⟨⟨i,hi.eventually⟩,fun _ hj => ⟨twoForm_analytic hj,nondegenerate hsum hj,
      inverse_ambient hsum hx (hr x hx hs) hj⟩⟩

/-- The same test for competitors in X uses the inclusion of ker dF / ℂx
and the restricted sharp map. -/
inductive CubicTangentialAt {A : Type} [TopologicalSpace A] (F : Poly k m)
    (u : A → Point k m) (a : A) : Prop
  | chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (g : E → Space k m) (t : A → E) (ht : ContinuousAt t a)
      (hg : AnalyticAt ℂ g (t a))
      (hl : ∀ᶠ y in 𝓝 a, ∃ h : g (t y) ≠ 0, Projectivization.mk ℂ (g (t y)) h = u y)
      (hd : ∀ᶠ z in 𝓝 (t a), ∀ v, ∃ h : differential F (g z) (fderiv ℂ g z v) = 0,
        tangentClass F (g z) (fderiv ℂ g z v) h ∈ (restrictedSharp F (g z)).range)

theorem CubicTangentialAt.ambient {A : Type} [TopologicalSpace A]
    {F : Poly k m} {u : A → Point k m} {a : A} (h : CubicTangentialAt F u a) :
    TangentialAt F u a := by
  cases h with
  | chart g t ht hg hl hd =>
    refine .chart g t ht hg hl ?_
    filter_upwards [hd] with z hz
    intro v
    obtain ⟨hv,φ,hφ⟩ := hz v
    exact ⟨Subspace.dualLift (tangent F (g z)) φ,congrArg Subtype.val hφ⟩

structure CubicLeaf {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (S : Set (Point k m)) : Prop where
  leaf : SymplecticLeaf F f S
  onCubic : ∀ p ∈ S, eval p.rep F = 0
  tangents : ∀ x (hx : x ≠ 0), Projectivization.mk ℂ x hx ∈ S →
    Function.Injective (toCubic hsum x) ∧ (toCubic hsum x).range = (restrictedSharp F x).range ∧
    ∀ i, Valid F i x → ∀ (φ : Dual ℂ (tangent F x)) (u v : Vertical f x),
      toCubic hsum x u = restrictedSharp F x φ →
        twoForm F i x ![u.val,v.val] = φ (toCubic hsum x v)
  maximal : ∀ (A : Type) [TopologicalSpace A] [ConnectedSpace A] (u : A → Point k m),
    Continuous u → (∀ a, eval (u a).rep F = 0) →
    (∀ a b, finrank ℂ (restrictedSharp F (u a).rep).range =
      finrank ℂ (restrictedSharp F (u b).rep).range) →
    (∀ a, CubicTangentialAt F u a) → ∀ a, u a ∈ S → Set.range u ⊆ S

theorem cubic_leaf {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (b : WeightedSpace k m) (p : Point (k+1) m)
    (hp : p ∈ cubicFibre F f hf b) :
    CubicLeaf hsum (connectedComponentIn (cubicFibre F f hf b) p) := by
  have hleaf : SymplecticLeaf F f (connectedComponentIn (cubicFibre F f hf b) p) := by
    rw [cubicFibre_eq hsum hf] at hp ⊢
    exact ambient_leaf hsum hf hF (Nat.succ_pos _) _ p hp
  refine ⟨hleaf,fun _ h => (connectedComponentIn_subset _ _ h).1,?_,?_⟩
  · intro x hx hs
    have hr := (hleaf.charts x hx hs).2.1
    obtain ⟨hi,he⟩ := vertical_cubic hsum hx hr
    exact ⟨hi,he,fun _ hv => inverse_cubic hsum hx hr hv⟩
  · intro A _ _ u hu _ hrt ht
    simp only [restricted_rank] at hrt
    exact hleaf.maximal A u hu hrt (fun a => (ht a).ambient)

end NcCubic.Paper.Integrals
