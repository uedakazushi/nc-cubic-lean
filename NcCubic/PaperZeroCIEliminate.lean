/- A polynomial certificate for excluding a nontrivial row relation at
a nonzero solution. The variables include the coefficients of the row
relation and an inverse to the product of two specified coordinates. -/
module

public import NcCubic.PaperZeroCIParametric
public import NcCubic.PaperZeroCIGeneric
public import NcCubic.PaperZeroCIFiber

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero.Parametric
open MvPolynomial

variable {σ ι τ : Type} [Fintype τ] [Fintype ι] (G : ι → MvPolynomial σ ℂ)
    (U : ι → τ → MvPolynomial σ ℂ) (w : σ × ι)

abbrev Index (σ ι τ : Type) := τ ⊕ σ ⊕ ι ⊕ Unit
abbrev B (σ ι τ : Type) := MvPolynomial (Index σ ι τ) ℂ
abbrev xMap : MvPolynomial σ ℂ →ₐ[ℂ] B σ ι τ := rename (fun a => .inr (.inl a))
abbrev pMap : MvPolynomial τ ℂ →ₐ[ℂ] B σ ι τ := rename Sum.inl
abbrev weights (i : ι) : B σ ι τ := X (.inr (.inr (.inl i)))
abbrev extra : B σ ι τ := X (.inr (.inr (.inr ())))

variable {R : Type} [CommRing R] [Algebra ℂ R] (p : τ → R)
  (φ : MvPolynomial σ ℂ →ₐ[ℂ] R) (c : ι → R) (z : R)

def equations : ι ⊕ σ ⊕ Unit → R
  | .inl i => value p φ (G i) (U i)
  | .inr (.inl a) => ∑ i, c i * partialValue p φ (G i) (U i) a
  | .inr (.inr _) => z * (φ (X w.1) * c w.2) - 1

def ideal : Ideal (B σ ι τ) :=
  Ideal.span (Set.range (equations G U w (fun t => X (.inl t)) xMap weights extra))

theorem ideal_le_iff (ψ : B σ ι τ →ₐ[ℂ] R)
    (hp : ∀ t, ψ (X (.inl t)) = p t)
    (hx : ψ.comp xMap = φ) (hc : ∀ i, ψ (weights i) = c i) (hz : ψ extra = z) :
    ideal G U w ≤ RingHom.ker ψ ↔
      (∀ i, value p φ (G i) (U i) = 0) ∧
      (∀ a, ∑ i, c i * partialValue p φ (G i) (U i) a = 0) ∧
      z * (φ (X w.1) * c w.2) = 1 := by
  have hxx (g : MvPolynomial σ ℂ) : ψ (xMap g) = φ g := DFunLike.congr_fun hx g
  simp only [ideal,Ideal.span_le,Set.range_subset_iff,SetLike.mem_coe,RingHom.mem_ker,
    Sum.forall,equations,partialValue,value,map_add,map_sub,map_one,map_sum,map_mul,
    hxx,hp,hc,hz,sub_eq_zero,forall_const]

omit [Fintype ι] [Fintype τ] in
theorem comp_p (ψ : B σ ι τ →ₐ[ℂ] R) (hp : ∀ t, ψ (X (.inl t)) = p t) :
    ψ.comp pMap = aeval p := by
  apply MvPolynomial.algHom_ext
  intro t
  rw [AlgHom.comp_apply,pMap,rename_X,hp,aeval_X]

theorem certificate (h : GenericRank G U) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧ pMap g ∈ ideal G U w := by
  refine eliminate ℂ pMap.toRingHom (ideal G U w) ?_
  intro L _ _ ψ hi hk
  let p := fun t => ψ (X (.inl t))
  let φ := ψ.comp xMap
  let c := fun i => ψ (weights i)
  have hie : Function.Injective (aeval p : MvPolynomial τ ℂ →ₐ[ℂ] L) := by
    rw [← comp_p p ψ (fun _ => rfl)]
    exact hi
  obtain ⟨hz,hc,he⟩ := (ideal_le_iff G U w p φ c (ψ extra) ψ (fun _ => rfl)
    rfl (fun _ => rfl) rfl).mp hk
  have hx : φ (X w.1) ≠ 0 := by
    intro h
    simp [h] at he
  have hzero := h L p φ hie ⟨w.1,hx⟩ hz c hc w.2
  simp [hzero] at he

theorem specialize_mem (g : MvPolynomial τ ℂ) (hg : pMap g ∈ ideal G U w)
    (hv : ∀ i, value p φ (G i) (U i) = 0)
    (hr : ∀ a, ∑ i, c i * partialValue p φ (G i) (U i) a = 0)
    (he : z * (φ (X w.1) * c w.2) = 1) : aeval p g = 0 := by
  let ψ : B σ ι τ →ₐ[ℂ] R := aeval (Sum.elim p (Sum.elim (fun a => φ (X a))
    (Sum.elim c (fun _ => z))))
  have hp : ∀ t, ψ (X (.inl t)) = p t := by simp [ψ]
  have hx : ψ.comp xMap = φ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [ψ,xMap]
  have hle := (ideal_le_iff G U w p φ c z ψ hp hx (by simp [ψ,weights])
    (by simp [ψ,extra])).mpr ⟨hv,hr,he⟩
  rw [← comp_p p ψ hp]
  exact RingHom.mem_ker.mp (hle hg)

end NcCubic.Paper.ResidualZero.Parametric
