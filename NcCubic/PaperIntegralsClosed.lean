/- Closedness of the inverse two-form on the affine slices. In particular
its actual exterior derivative after parametrization is zero. -/
module
public import NcCubic.PaperIntegralsCyclic

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module Matrix
variable {k m : ℕ}

theorem derivative_summand {F : Poly k m} {x : Space k m} {s : Fin k} {i : Fin 3}
    (h : grad F x s i ≠ 0) (v : Fin 2 → Space k m) (w : Space k m) :
    fderiv ℂ (fun y => summand F s i y v) x w =
      fderiv ℂ (factor F s i) x (area m s i v • w) := by
  have he : (fun y => summand F s i y v) = area m s i v • factor F s i := by
    funext y
    exact mul_comm _ _
  rw [he,fderiv_const_smul (factor_analytic h).differentiableAt,map_smul]
  rfl

theorem closed_summand {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {x : Space k m} {s : Fin k} {i : Fin 3}
    (h : grad F x s i ≠ 0) (v : Fin 3 → Space k m) (hv : ∀ l, v l ∈ Vertical f x) :
    extDeriv (summand F s i) x v = 0 := by
  rw [extDeriv_apply (summand_analytic h).differentiableAt,Fin.sum_univ_three]
  simp only [derivative_summand h,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    pow_zero,pow_one,one_smul,neg_smul,neg_sq,one_pow,← sub_eq_add_neg]
  have he := factor_derivative_zero hsum h v hv
  rw [cyclic,map_add,map_sub] at he
  exact he

theorem closed_twoForm {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {j : Fin k → Fin 3} {x : Space k m} (h : Valid F j x)
    (v : Fin 3 → Space k m) (hv : ∀ l, v l ∈ Vertical f x) :
    extDeriv (twoForm F j) x v = 0 := by
  suffices ∀ t : Finset (Fin k),
      extDeriv (fun y => ∑ s ∈ t, summand F s (j s) y) x v = 0 from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  | @insert s t hs ih =>
    simp only [Finset.sum_insert hs]
    have ht : AnalyticAt ℂ (fun y => ∑ s ∈ t, summand F s (j s) y) x :=
      t.analyticAt_fun_sum fun s _ => summand_analytic (h s)
    rw [extDeriv_fun_add (summand_analytic (h s)).differentiableAt ht.differentiableAt,
      ContinuousAlternatingMap.add_apply,ih,add_zero]
    exact closed_summand hsum (h s) v hv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def pullback (ω : Space k m → Two k m) (g : E → Space k m) (t : E) :
    E [⋀^Fin 2]→L[ℂ] ℂ :=
  (ω (g t)).compContinuousLinearMap (fderiv ℂ g t)

/-- Closedness in arbitrary analytic parameters on the fixed-level slice. -/
theorem closed_pullback {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {j : Fin k → Fin 3} {g : E → Space k m} {t : E}
    (hg : AnalyticAt ℂ g t) (h : Valid F j (g t)) {z : Values k m}
    (hc : ∀ᶠ y in 𝓝 t, values (system f) (g y) = z) :
    extDeriv (pullback (twoForm F j) g) t = 0 := by
  have he : values (system f) ∘ g =ᶠ[𝓝 t] Function.const E z := hc
  have hd : fderiv ℂ (values (system f) ∘ g) t = 0 :=
    he.fderiv_eq.trans (congrFun (fderiv_const _) t)
  rw [fderiv_comp t (analyticAt_values _ _).differentiableAt hg.differentiableAt] at hd
  have hv (v : E) : fderiv ℂ g t v ∈ Vertical f (g t) := by
    have hv := DFunLike.congr_fun hd v
    rw [ContinuousLinearMap.comp_apply,fderiv_values] at hv
    exact hv
  unfold pullback
  rw [extDeriv_pullback (r := ⊤) (twoForm_analytic h).differentiableAt hg.contDiffAt le_top]
  ext1 v
  exact closed_twoForm hsum h (fderiv ℂ g t ∘ v) (fun i => hv (v i))

end NcCubic.Paper.Integrals
