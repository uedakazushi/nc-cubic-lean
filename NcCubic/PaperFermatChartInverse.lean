/- The chart maps provide algebraic injections both ways between
the reduced coordinate algebra and the polynomial algebra in the
expected number of coordinates. -/
module
public import NcCubic.PaperFermatChart
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial
variable {N : ℕ} (ρ : Partition N) {K : Type*} [Field K] [Algebra ℂ K]

def inverseChart (x : Param N →ₐ[ℂ] K) : ChartVar ρ → K
  | .inl B => x (u (pivot ρ B))
  | .inr (a,j) => normalFrame x (pivot ρ (owner ρ j.val)) a j.val

theorem echelon_normal (x : Param N →ₐ[ℂ] K) (B : Part ρ)
    (hd : x (u (pivot ρ B)) ≠ 0) (a : Fin 3) (j : Fin N) (hj : owner ρ j = B) :
    echelon ρ (inverseChart ρ x) a j = normalFrame x (pivot ρ B) a j := by
  by_cases h : j ∈ Set.range (pivotPos ρ)
  · obtain ⟨⟨C,b⟩,rfl⟩ := h
    have he : C = B := by simpa [pivotPos] using hj
    subst C
    exact (echelon_pivot ρ _ _ a b).trans (normalFrame_pivot _ _ hd a b).symm
  · rw [echelon_free ρ _ a ⟨j,h⟩]
    simp only [inverseChart,hj]

theorem chart_inverse (x : Param N →ₐ[ℂ] K) (hx : coneIdeal ρ ≤ RingHom.ker x.toRingHom)
    (hd : ∀ B, x (u (pivot ρ B)) ≠ 0) : chart ρ (inverseChart ρ x) = x := by
  apply algHom_ext
  intro i
  by_cases hi : ∃ B, Inside ρ B i
  · obtain ⟨B,hi⟩ := hi
    have h := patch_plucker x _ i (hd B) (hx (relation_mem ρ (inside_pivot ρ B) hi))
    rw [chart_in ρ _ hi]
    rw [patch, plucker_scale] at h
    exact (congrArg (x (u (pivot ρ B)) * ·) (plucker_congr i
      (fun a b => echelon_normal ρ x B (hd B) a (i b) (hi b)))).trans h
  · rw [chart,frames_out ρ _ hi]
    exact (show x (u i) = 0 from hx (u_mem ρ hi)).symm

def chartPullback : Cone ρ →ₐ[ℂ] ChartAlgebra ρ :=
  Ideal.Quotient.liftₐ (coneIdeal ρ) (chartMap ρ)
    (fun _ hp => coneIdeal_le ρ _ hp)

theorem chartPullback_mk (p : Param N) :
    chartPullback ρ (coneQuotient ρ p) = chartMap ρ p := rfl

theorem chartPullback_injective : Function.Injective (chartPullback ρ) := by
  let T := IsScalarTower.toAlgHom ℂ (Cone ρ) (FractionRing (Cone ρ))
  let x := T.comp (coneQuotient ρ)
  have hi : Function.Injective T := IsFractionRing.injective _ _
  have hx : coneIdeal ρ ≤ RingHom.ker x.toRingHom := by
    intro p hp
    change T (Ideal.Quotient.mk (coneIdeal ρ) p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  have hd (B : Part ρ) : x (u (pivot ρ B)) ≠ 0 := by
    intro h0
    apply u_not_mem ρ (inside_pivot ρ B) (pivot ρ B).injective
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hi (h0.trans (map_zero T).symm))
  have he : (aeval (inverseChart ρ x)).comp (chartPullback ρ) = T := by
    apply Ideal.Quotient.algHom_ext ℂ
    exact (chart_specialize ρ _).trans (chart_inverse ρ x hx hd)
  intro p q h
  apply hi
  rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,h]

def selected : ChartVar ρ → Triple N
  | .inl B => pivot ρ B
  | .inr (a,j) => freeMinor ρ a j

def parameters : ChartAlgebra ρ →ₐ[ℂ] Cone ρ :=
  aeval (fun i => coneQuotient ρ (u (selected ρ i)))

def ratios (w : ChartVar ρ → K) : ChartVar ρ → K
  | .inl B => w (.inl B)
  | .inr (a,j) => w (.inr (a,j)) / w (.inl (owner ρ j.val))

theorem chart_selected (w : ChartVar ρ → K) (hw : ∀ B, w (.inl B) ≠ 0) (i : ChartVar ρ) :
    chart ρ (ratios ρ w) (u (selected ρ i)) = w i := by
  rcases i with B | ⟨a,j⟩
  · exact chart_pivot _ _ _
  · rw [selected,chart_free,ratios,ratios,mul_div_cancel₀ _ (hw _)]

theorem parameters_injective : Function.Injective (parameters ρ) := by
  let T := IsScalarTower.toAlgHom ℂ (ChartAlgebra ρ) (FractionRing (ChartAlgebra ρ))
  let w : ChartVar ρ → FractionRing (ChartAlgebra ρ) := fun i => T (X i)
  have hi : Function.Injective T := IsFractionRing.injective _ _
  have hw (B : Part ρ) : w (.inl B) ≠ 0 := (map_ne_zero_iff T hi).mpr (X_ne_zero _)
  let g := (aeval (ratios ρ w)).comp (chartPullback ρ)
  have he : g.comp (parameters ρ) = T := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,parameters,aeval_X]
    change (aeval (ratios ρ w)).comp (chartMap ρ) (u (selected ρ i)) = _
    rw [chart_specialize,chart_selected ρ w hw]
  intro p q h
  apply hi
  rw [← he]
  exact congrArg g h

end NcCubic.Paper.Fermat
