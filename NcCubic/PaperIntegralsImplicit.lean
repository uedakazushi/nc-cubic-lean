/- Holomorphic implicit-function coordinates at a submersion point. Both
directions are analytic and the parametrization has derivative inclusion. -/
module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem implicit_coordinates {f : E → F} {x : E} (hf : AnalyticAt ℂ f x)
    {D : E →ₗ[ℂ] F} (hd : ∀ v, fderiv ℂ f x v = D v) (hs : Function.Surjective D) :
    ∃ (g : D.ker → E) (p : E → D.ker),
      AnalyticAt ℂ g 0 ∧ AnalyticAt ℂ p x ∧ g 0 = x ∧ p x = 0 ∧
      (∀ v, fderiv ℂ g 0 v = v.val) ∧
      (∀ᶠ v in 𝓝 0, f (g v) = f x ∧ p (g v) = v) ∧
      (∀ᶠ y in 𝓝 x, f y = f x → g (p y) = y) := by
  let := FiniteDimensional.complete ℂ E
  let := FiniteDimensional.complete ℂ F
  let d := D.toContinuousLinearMap
  have hfd : HasStrictFDerivAt f d x := by
    have h : fderiv ℂ f x = d := ContinuousLinearMap.ext hd
    exact h ▸ hf.hasStrictFDerivAt
  have hr : d.range = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨A,hA⟩ := d.ker_closedComplemented_of_finiteDimensional_range
  let p := fun y : E => A (y-x)
  let φ : ImplicitFunctionData ℂ E F d.ker :=
    ⟨f,d,p,A,x,hfd,A.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x),
      hr,LinearMap.range_eq_of_proj hA,LinearMap.isCompl_of_proj hA⟩
  let e := φ.toOpenPartialHomeomorph
  let g := φ.implicitFunction (f x)
  have hp : p x = 0 := by simp [p]
  have hap : AnalyticAt ℂ p x := by
    have hh : AnalyticAt ℂ (fun y => y-x) x := analyticAt_id.sub analyticAt_const
    exact (A.analyticAt _).comp hh
  have he : AnalyticAt ℂ φ.prodFun x := by
    rw [show φ.prodFun = fun y => (f y,p y) from funext (fun y => φ.prodFun_apply y)]
    exact hf.prod hap
  have het : (f x,(0 : d.ker)) ∈ e.target := by
    rw [← hp]
    exact φ.map_pt_mem_toOpenPartialHomeomorph_target
  have hae : e.symm (f x,0) = x := by
    rw [← hp]
    have hl := e.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
    rw [show e φ.pt = (f x,p x) from φ.toOpenPartialHomeomorph_apply φ.pt] at hl
    exact hl
  have ge (v : d.ker) : g v = e.symm (f x,v) := φ.implicitFunction_apply
  obtain ⟨B,hB⟩ := φ.isInvertible_fderiv_prodFun
  have hse : AnalyticAt ℂ e.symm (f x,0) := by
    refine e.analyticAt_symm (i := B) het ?_ ?_
    · rw [hae,show ⇑e = φ.prodFun from φ.toOpenPartialHomeomorph_coe]
      exact he
    · rw [hae,show ⇑e = φ.prodFun from φ.toOpenPartialHomeomorph_coe]
      exact hB.symm
  have hg : AnalyticAt ℂ g 0 := by
    rw [funext ge]
    exact hse.comp (analyticAt_const.prod analyticAt_id)
  refine ⟨g,p,hg,hap,(ge 0).trans hae,hp,?_,?_,?_⟩
  · intro v
    have hv := φ.fderiv_implicitFunction_apply_eq_iff (x := v) (y := v.val) |>.mpr ⟨v.property,hA v⟩
    rw [show φ.rightFun φ.pt = 0 from hp] at hv
    exact hv
  · have ht : Tendsto (fun v : d.ker => (f x,v)) (𝓝 0) (𝓝 (φ.prodFun φ.pt)) := by
      rw [φ.prodFun_apply,show φ.rightFun φ.pt = 0 from hp]
      exact tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ((ht.eventually φ.leftFun_implicitFunction).and
      (ht.eventually φ.rightFun_implicitFunction))
  · filter_upwards [φ.implicitFunction_apply_image] with y hy
    intro h
    change φ.implicitFunction (f y) (p y) = y at hy
    rw [h] at hy
    exact hy

end NcCubic.Paper.Integrals
