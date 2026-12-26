/- Use the ordinary complex topology on the space of lines, i.e. the
quotient topology of the punctured complex vector space. -/
module
public import NcCubic.PaperFibresGeneric

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Filter Topology
variable {k m : ℕ}

abbrev Point (k m : ℕ) := Projectivization ℂ (Space k m)
abbrev Nonzero (k m : ℕ) := { x : Space k m // x ≠ 0 }

scoped instance projectiveTopology : TopologicalSpace (Point k m) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

theorem continuous_mk : Continuous (Projectivization.mk' ℂ : Nonzero k m → Point k m) :=
  continuous_coinduced_rng

theorem mk_smul {a : ℂ} (ha : a ≠ 0) (x : Space k m) (hx : x ≠ 0) :
    Projectivization.mk ℂ (a • x) (smul_ne_zero ha hx) = Projectivization.mk ℂ x hx :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a,rfl⟩

theorem open_mk : IsOpenMap (Projectivization.mk' ℂ : Nonzero k m → Point k m) := by
  intro t ht
  rw [isOpen_coinduced,isOpen_iff_mem_nhds]
  rintro x ⟨y,hy,h⟩
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ y.val x.val y.property x.property).mp h
  have ha0 : a ≠ 0 := fun h0 => y.property (by rw [← ha,h0,zero_smul])
  let f : Nonzero k m → Nonzero k m := fun z => ⟨a • z.val,smul_ne_zero ha0 z.property⟩
  have hc : Continuous f := by
    have hh : Continuous (fun z : Nonzero k m => a • z.val) :=
      (continuous_subtype_val : Continuous (Subtype.val : Nonzero k m → Space k m)).const_smul a
    exact hh.subtype_mk (fun z => smul_ne_zero ha0 z.property)
  have hfx : f x ∈ t := (show f x = y from Subtype.ext ha).symm ▸ hy
  refine Filter.mem_of_superset (hc.continuousAt (ht.mem_nhds hfx)) ?_
  intro z hz
  exact ⟨f z,hz,mk_smul ha0 z.val z.property⟩

/-- Descending a local chart that is constant on scalar orbits. -/
theorem continuousAt_descend {E : Type} [TopologicalSpace E] (g : Point k m → E)
    {x : Space k m} (hx : x ≠ 0)
    (h : ContinuousAt (g ∘ Projectivization.mk' ℂ) (⟨x,hx⟩ : Nonzero k m)) :
    ContinuousAt g (Projectivization.mk ℂ x hx) := by
  change Tendsto g (𝓝 (Projectivization.mk' ℂ (⟨x,hx⟩ : Nonzero k m))) _
  rw [← open_mk.map_nhds_eq continuous_mk.continuousAt]
  exact tendsto_map'_iff.mpr h

/-- Total notation for projecting a locally nonzero parametrization. -/
def project (p : Point k m) (x : Space k m) : Point k m := by
  classical
  exact if hx : x ≠ 0 then Projectivization.mk ℂ x hx else p

theorem project_of_ne (p : Point k m) {x : Space k m} (hx : x ≠ 0) :
    project p x = Projectivization.mk ℂ x hx := by simp [project,hx]

theorem continuousAt_project (p : Point k m) {x : Space k m} (hx : x ≠ 0) :
    ContinuousAt (project p) x := by
  apply (continuousWithinAt_iff_continuousAt
    (isOpen_ne.mem_nhds hx : {v : Space k m | v ≠ 0} ∈ 𝓝 x)).mp
  refine ContinuousOn.continuousWithinAt ?_ hx
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_mk.congr (fun y => (project_of_ne p y.property).symm)

/-- Analytic parametrizations of the level set through a point stay in
its connected component on sufficiently small balls. -/
theorem eventually_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → Point k m} {S : Set (Point k m)}
    (ho : ∀ᶠ t in 𝓝 0, ContinuousAt g t ∧ g t ∈ S) :
    ∀ᶠ t in 𝓝 0, g t ∈ connectedComponentIn S (g 0) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp ho
  have hc : ContinuousOn g (Metric.ball 0 r) :=
    fun t ht => (he ht).1.continuousWithinAt
  have hs : g '' Metric.ball 0 r ⊆ S := by
    rintro _ ⟨t,ht,rfl⟩
    exact (he ht).2
  have hmem : g 0 ∈ g '' Metric.ball 0 r := ⟨0,Metric.mem_ball_self hr,rfl⟩
  have hi := ((convex_ball (0 : E) r).isPreconnected.image g hc).subset_connectedComponentIn hmem hs
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0:E) hr) fun t ht => hi ⟨t,ht,rfl⟩

end NcCubic.Paper.Integrals
