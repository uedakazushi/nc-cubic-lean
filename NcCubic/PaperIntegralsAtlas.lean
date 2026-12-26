/- Explicit holomorphic coordinates for a connected component of a
projective fibre. The inverse coordinate map is analytic on homogeneous
lifts. Thus the overlap maps too are analytic. -/
module
public import NcCubic.PaperIntegralsTangent
public import NcCubic.PaperIntegralsImplicit

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module
variable {k m : ℕ}

/-- A neighborhood chart based at [x]. The model is the tangent to the
ordinary affine level set through x. We record both inverse identities
as germs in the usual complex topology. -/
def ChartAt (F : Poly k m) (f : Potentials k m) (S : Set (Point k m))
    (x : Space k m) (hx : x ≠ 0) : Prop :=
  let o := Projectivization.mk ℂ x hx
  ∃ (g : Vertical f x → Space k m) (p : Point k m → Vertical f x),
    AnalyticAt ℂ g 0 ∧ AnalyticAt ℂ (p ∘ project o) x ∧ ContinuousAt p o ∧
    g 0 = x ∧ p o = 0 ∧ (∀ v, fderiv ℂ g 0 v = v.val) ∧
    (∀ᶠ t in 𝓝 0, ∃ ht : g t ≠ 0,
      values (system f) (g t) = values (system f) x ∧
      Projectivization.mk ℂ (g t) ht ∈ S ∧ p (Projectivization.mk ℂ (g t) ht) = t ∧
      ∀ v, (ℂ ∙ g t).mkQ (fderiv ℂ g t v) ∈ (ambientSharp F (g t)).range) ∧
    (∀ᶠ q in 𝓝 o, q ∈ S → ∃ hq : g (p q) ≠ 0, Projectivization.mk ℂ (g (p q)) hq = q)

theorem ChartAt.tangential {F : Poly k m} {f : Potentials k m} {S : Set (Point k m)}
    {x : Space k m} (hx : x ≠ 0) (h : ChartAt F f S x hx)
    (hs : Projectivization.mk ℂ x hx ∈ S) :
    TangentialAt F (Subtype.val : S → Point k m) ⟨Projectivization.mk ℂ x hx,hs⟩ := by
  obtain ⟨g,p,hg,_,hc,_,hp,_,hl,hr⟩ := h
  have hval : ContinuousAt (Subtype.val : S → Point k m) ⟨Projectivization.mk ℂ x hx,hs⟩ :=
    continuous_subtype_val.continuousAt
  refine .chart g (p ∘ Subtype.val) (ContinuousAt.comp (f := Subtype.val) hc hval) ?_ ?_ ?_
  · simpa only [Function.comp_apply,hp] using hg
  · exact (hval.eventually hr).mono
      fun y hy => hy y.property
  · simp only [Function.comp_apply,hp]
    exact hl.mono fun _ ht => ht.choose_spec.2.2.2

/-- The implicit parametrization lands in the component, not just the
set-theoretic fibre. A small open ball maps continuously into that fibre. -/
theorem component_coordinates {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) {b : WeightedSpace k m} {o : Point k m}
    {x : Space k m} (hx : x ≠ 0) (hr : RegularAt F x)
    (hs : Projectivization.mk ℂ x hx ∈ connectedComponentIn (ambientFibre F f hf b) o) :
    ∃ (g : Vertical f x → Space k m) (r : Space k m → Vertical f x),
      AnalyticAt ℂ g 0 ∧ AnalyticAt ℂ r x ∧ g 0 = x ∧ r x = 0 ∧
      (∀ v, fderiv ℂ g 0 v = v.val) ∧
      (∀ᶠ t in 𝓝 0, ∃ ht : g t ≠ 0, values (system f) (g t) = values (system f) x ∧
        Projectivization.mk ℂ (g t) ht ∈ connectedComponentIn (ambientFibre F f hf b) o ∧
        r (g t) = t ∧ ∀ v, (ℂ ∙ g t).mkQ (fderiv ℂ g t v) ∈ (ambientSharp F (g t)).range) ∧
      (∀ᶠ y in 𝓝 x, values (system f) y = values (system f) x → g (r y) = y) := by
  obtain ⟨g,r,hg,hr',hg0,hr0,hd,hl,hinv⟩ := implicit_coordinates
    (analyticAt_values (system f) x) (fderiv_values _ _) (dvalues_surjective hsum x hr.1)
  refine ⟨g,r,hg,hr',hg0,hr0,hd,?_,hinv⟩
  have hgn : Tendsto g (𝓝 0) (𝓝 x) := by simpa only [hg0] using hg.continuousAt.tendsto
  have hne := hgn.eventually (isOpen_ne.eventually_mem hx)
  have hreg := hgn.eventually (eventually_regular hsum hf hr)
  have hmap := (connectedComponentIn_subset _ _ hs).1
  let l := project o ∘ g
  have hstay : ∀ᶠ t in 𝓝 0, l t ∈ connectedComponentIn (ambientFibre F f hf b) (l 0) := by
    apply eventually_component
    filter_upwards [hne,hreg,hl,hg.eventually_analyticAt] with t ht hrt hlt hgt
    refine ⟨(continuousAt_project o ht).comp hgt.continuousAt,?_⟩
    rw [show l t = _ from project_of_ne o ht]
    refine ⟨?_,(rankAt_mk hF _ ht).trans (regular_ranks ht hrt).2⟩
    change partialPoint (values (system f) (g t)) = some b
    rw [hlt.1]
    exact hmap
  have hlo : l 0 = Projectivization.mk ℂ x hx := by
    rw [show l 0 = project o (g 0) from rfl,hg0,project_of_ne o hx]
  rw [hlo,← connectedComponentIn_eq hs] at hstay
  filter_upwards [hne,hreg,hl.eventually_nhds,hg.eventually_analyticAt,hstay]
    with t ht hrt hlt hgt ht'
  rw [show l t = _ from project_of_ne o ht] at ht'
  exact ⟨ht,hlt.self_of_nhds.1,ht',hlt.self_of_nhds.2,
    tangent_of_constant hsum hgt ht hrt (hlt.mono fun _ hv => hv.1)⟩

theorem chart_component {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hk : 0 < k) {b : WeightedSpace k m} {o : Point k m}
    {x : Space k m} (hx : x ≠ 0)
    (hs : Projectivization.mk ℂ x hx ∈ connectedComponentIn (ambientFibre F f hf b) o) :
    ChartAt F f (connectedComponentIn (ambientFibre F f hf b) o) x hx := by
  obtain ⟨hmap,hrk⟩ := connectedComponentIn_subset _ _ hs
  rw [rankAt_mk hF] at hrk
  have hr := (rank_iff_regular hk hx).mp hrk
  obtain ⟨g,r,hg,hr',hg0,hr0,hd,hl,hinv⟩ := component_coordinates hsum hf hF hx hr hs
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ((regular_iff hsum hf x).mp hr).2
  obtain ⟨a,ha,hax,horb,he⟩ := exists_analytic_section (weight_system hf) hx j hj
  let p : Point k m → Vertical f x := fun q => r (a q.rep • q.rep)
  have hp (y : Space k m) (hy : y ≠ 0) :
      p (Projectivization.mk ℂ y hy) = r (a y • y) := by
    obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) y hy
    change r _ = _
    rw [← hc]
    exact congrArg r (horb y _ c.ne_zero)
  let q := Projectivization.mk ℂ x hx
  have hf0 : a x • x = x := by rw [hax,one_smul]
  have hra : AnalyticAt ℂ r (a x • x) := by rw [hf0]; exact hr'
  have hp' : AnalyticAt ℂ (p ∘ project q) x := by
    apply (hra.comp (f := fun y => a y • y) (ha.smul analyticAt_id)).congr
    filter_upwards [isOpen_ne.eventually_mem hx] with y hy
    exact (hp y hy).symm.trans (congrArg p (project_of_ne q hy).symm)
  have hc : ContinuousAt p q := by
    apply continuousAt_descend p hx
    have heq : (p ∘ Projectivization.mk' ℂ) = (p ∘ project q) ∘
        (Subtype.val : Nonzero k m → Space k m) := by
      funext y
      exact congrArg p (project_of_ne q y.property).symm
    rw [heq]
    exact hp'.continuousAt.comp continuous_subtype_val.continuousAt
  refine ⟨g,p,hg,hp',hc,hg0,?_,hd,?_,?_⟩
  · rw [hp,hf0,hr0]
  · have hgn : Tendsto g (𝓝 0) (𝓝 x) := by simpa only [hg0] using hg.continuousAt.tendsto
    filter_upwards [hl,hgn.eventually he] with t ht ha'
    obtain ⟨ht,hv,hs',hr'',hd'⟩ := ht
    exact ⟨ht,hv,hs',by rw [hp,ha'.2.2.2 hv,hr''],hd'⟩
  · have hsn : Tendsto (fun y => a y • y) (𝓝 x) (𝓝 x) := by
      have hn : ContinuousAt (fun y => a y • y) x := (ha.smul analyticAt_id).continuousAt
      simpa only [ContinuousAt,hf0] using hn
    apply Filter.Eventually.filter_mono (open_mk.nhds_le (⟨x,hx⟩ : Nonzero k m))
    rw [Filter.eventually_map]
    have hval : Tendsto Subtype.val (𝓝 (⟨x,hx⟩ : Nonzero k m)) (𝓝 x) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hval.eventually he,hval.eventually (hsn.eventually hinv)] with y hy hy'
    intro hys
    have hmy := (connectedComponentIn_subset _ _ hys).1
    have hpp : partialPoint (values (system f) y.val) =
        partialPoint (values (system f) x) := hmy.trans hmap.symm
    have hgn : g (p (Projectivization.mk' ℂ y)) = a y.val • y.val := by
      rw [Projectivization.mk'_eq_mk,hp]
      exact hy' (hy.2.2.1 hpp)
    rw [hgn]
    exact ⟨smul_ne_zero hy.1 y.property,mk_smul hy.1 y.val y.property⟩

end NcCubic.Paper.Integrals
