/- Add a free scaling parameter to an analytic chart on a leaf. The
derivative stays injective because the chart is transverse to scaling. -/
module
public import NcCubic.PaperIntegralsLeaf
public import NcCubic.PaperClosureDensity

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open BlockRank Log Fibres Integrals MvPolynomial Filter Topology Module
variable {k m : ℕ}

def coneOver (S : Set (Point k m)) : Set (Space k m) :=
  {x | ∃ hx : x ≠ 0, Projectivization.mk ℂ x hx ∈ S}

theorem coneOver_smul {S : Set (Point k m)} {x : Space k m} (hx : x ∈ coneOver S)
    {a : ℂ} (ha : a ≠ 0) : a • x ∈ coneOver S := by
  obtain ⟨hx,hs⟩ := hx
  exact ⟨smul_ne_zero ha hx,by rwa [mk_smul ha x hx]⟩

theorem cone_chart {F : Poly k m} {f : Potentials k m} {S : Set (Point k m)}
    (hs : SymplecticLeaf F f S) :
    ∃ (x : Space k m) (g : ℂ × Vertical f x → Space k m),
      finrank ℂ (ℂ × Vertical f x) = 2*k+1 ∧ AnalyticAt ℂ g 0 ∧
      Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ coneOver S := by
  obtain ⟨p,hp⟩ := hs.connected.nonempty
  let x := p.rep
  have hx : x ≠ 0 := p.rep_nonzero
  have hm : Projectivization.mk ℂ x hx ∈ S := by rwa [Projectivization.mk_rep p]
  obtain ⟨hc,_,hd,hi,_⟩ := hs.charts x hx hm
  obtain ⟨g,_,hg,_,_,hg0,_,hdg,hl,_⟩ := hc
  let a : ℂ × Vertical f x → ℂ := fun t => 1 + t.1
  let h : ℂ × Vertical f x → Space k m := g ∘ Prod.snd
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.add analyticAt_fst
  have hh : AnalyticAt ℂ h 0 := hg.comp (f := Prod.snd) analyticAt_snd
  refine ⟨x,a • h,by rw [finrank_prod,finrank_self,hd,add_comm],ha.smul hh,?_,?_⟩
  · have hda : fderiv ℂ a 0 = ContinuousLinearMap.fst ℂ ℂ (Vertical f x) := by
      rw [show a = (fun t => 1 + Prod.fst t) from rfl,fderiv_const_add,fderiv_fst]
    have hdh (v : ℂ × Vertical f x) : fderiv ℂ h 0 v = v.2.val := by
      rw [show h = g ∘ Prod.snd from rfl,
        fderiv_comp 0 hg.differentiableAt analyticAt_snd.differentiableAt,
        fderiv_snd,ContinuousLinearMap.comp_apply]
      exact hdg _
    have he (v : ℂ × Vertical f x) :
        fderiv ℂ (a • h) 0 v = v.2.val + v.1 • x := by
      rw [fderiv_smul ha.differentiableAt hh.differentiableAt,
        show a 0 = 1 by simp [a],one_smul,hda,add_apply,hdh,
        ContinuousLinearMap.smulRight_apply,show h 0 = x from hg0]
      rfl
    intro v w hv
    rw [he,he] at hv
    have ht := congrArg (ℂ ∙ x).mkQ hv
    have hzero : (ℂ ∙ x).mkQ x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self x)
    simp only [map_add,map_smul,hzero,smul_zero,add_zero] at ht
    have heq : v.2 = w.2 := hi ht
    rw [heq] at hv
    exact Prod.ext (smul_left_injective ℂ hx (add_left_cancel hv)) heq
  · have hzero : a 0 ≠ 0 := by simp [a]
    have htn : Tendsto Prod.snd (𝓝 (0 : ℂ × Vertical f x)) (𝓝 0) :=
      continuous_snd.continuousAt
    filter_upwards [ha.continuousAt.eventually_ne hzero,htn.eventually hl] with t ht ht'
    obtain ⟨hne,_,hs',_⟩ := ht'
    exact coneOver_smul ⟨hne,hs'⟩ ht

theorem leaf_dense {σ : Type} [Fintype σ] {F : Poly k m} {f : Potentials k m}
    {S : Set (Point k m)} (hs : SymplecticLeaf F f S)
    (L : (σ → ℂ) →ₗ[ℂ] Space k m) (hL : Function.Injective L)
    (hr : coneOver S ⊆ L.range) {I : Ideal (RingOf σ)} (hI : I.IsPrime)
    (hsub : I ≤ vanishingIdeal ℂ (L ⁻¹' coneOver S))
    (hd : I.height + ↑(2*k+1) = (Nat.card σ : ℕ∞)) :
    vanishingIdeal ℂ (L ⁻¹' coneOver S) = I := by
  obtain ⟨x,g,he,hg,hi,hz⟩ := cone_chart hs
  obtain ⟨u,hu,hinj,hlu⟩ := lift_immersion hg hi L hL (hz.mono fun _ h => hr h)
  apply dense_of_immersion hu hinj _ hI hsub (by rwa [he])
  filter_upwards [hz,hlu] with t ht ht'
  change L (u t) = g t at ht'
  exact Set.mem_preimage.mpr (ht'.symm ▸ ht)

end NcCubic.Paper.Closure
