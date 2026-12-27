/- Height k for any fibre component through the regular part in
the positive-centre chart, with no condition at infinity. -/
module
public import NcCubic.PaperFamilyResidualFlag

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Closure
open scoped Classical
variable {k m : ℕ} {f : Potentials k (m+1)} {F : Poly k (m+1)}

def coordinates (c : Fin (m+1) → ℂ) : BlockIndex k (m+1) → Poly k 1 :=
  Sum.elim (fun i => X (.inl i)) (fun j => C (c j) * X (.inr 0))

theorem pull_explicit (c : Fin (m+1) → ℂ) :
    pull (linear k c) = aeval (coordinates c) := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro x
  rw [eval_pull,eval_X,aeval_X]
  rcases i with ⟨s,i⟩ | j
  · simp [coordinates,linear_active]
  · simp [coordinates,linear_center]

theorem derivative_pull (c : Fin (m+1) → ℂ) (G : Poly k (m+1)) (s : Fin k) (i : Fin 3) :
    pderiv (.inl (s,i)) (pull (linear k c) G) =
      pull (linear k c) (pderiv (.inl (s,i)) G) := by
  rw [pull_explicit,pderiv_aeval,Fintype.sum_sum_type]
  simp [coordinates,pderiv_X,Pi.single_apply]

theorem derivative_center (hsum : F = ∑ s, part f s)
    (c : Fin (m+1) → ℂ) (d : Fin k → ℂ) (s : Fin k) (i : Fin 3) :
    pderiv (.inl (s,i)) (centerEquations f c d s) =
      pull (linear k c) (pderiv (.inl (s,i)) F) := by
  have hder : pderiv (.inl (s,i)) F = pderiv (.inl (s,i)) (part f s) := by
    rw [hsum]
    exact pderiv_block_sum f s i
  rw [centerEquations,map_sub,derivative_pull,hder]
  simp [pderiv_X]

variable (P : Ideal (Poly k 1)) (c : Fin (m+1) → ℂ) (d : Fin k → ℂ)

/-- Shifts in all the other blocks do not affect the s-th equation. -/
theorem unshifted (a : Fin k → Fin 3) (I : Finset (Fin k)) (s : Fin k) (hs : s ∉ I)
    (hm : centerEquations f c d s ∈ P) :
    centerEquations f c d s ∈
      node P ((fun i => Sum.inl (i,a i)) '' (I : Set (Fin k))) := by
  let U : Set (BlockIndex k 1) := (fun i => Sum.inl (i,a i)) '' (I : Set (Fin k))
  have h0 : Sum.inr (0 : Fin 1) ∉ U := by simp [U]
  have h1 (i : Fin 3) : Sum.inl (s,i) ∉ U := by
    rintro ⟨j,hj,h⟩
    have he : j = s := congrArg Prod.fst (Sum.inl.inj h)
    exact hs (he ▸ hj)
  have he : perturb P U (pull (linear k c) (part f s)) =
      perturb P ∅ (pull (linear k c) (part f s)) := by
    rw [pull_explicit,part,aeval_rename]
    let ρ := aeval (coordinates c ∘ blockVariable s) (R := ℂ)
    have hh : (perturb P U).comp ρ.toRingHom = (perturb P ∅).comp ρ.toRingHom := by
      ext i
      · simp [ρ]
      · cases i <;> simp [ρ,coordinates,blockVariable,h0,h1]
    exact DFunLike.congr_fun hh _
  have hem : centerEquations f c d s ∈ node P ∅ := (node_empty P).symm ▸ hm
  change perturb P ∅ (centerEquations f c d s) = 0 at hem
  change perturb P U (centerEquations f c d s) = 0
  rw [centerEquations,map_sub,he,map_mul,map_pow,perturb_C,perturb_X,ite_eq_right h0]
  simpa only [centerEquations,map_sub,map_mul,map_pow,perturb_C,perturb_X,
    Set.notMem_empty,↓reduceIte] using hem

theorem height_lower [P.IsPrime] (hsum : F = ∑ s, part f s)
    (hmem : ∀ s, centerEquations f c d s ∈ P)
    (y : Space k 1) (hy : ∀ p ∈ P, eval y p = 0)
    (hgrad : ∀ s, grad F (linear k c y) s ≠ 0) :
    (k : ℕ∞) ≤ P.height := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice fun s => Function.ne_iff.mp (hgrad s)
  have hd (s : Fin k) : pderiv (.inl (s,a s)) (centerEquations f c d s) ∉ P := by
    intro h
    have hz := hy _ h
    rw [derivative_center hsum,eval_pull] at hz
    exact ha s hz
  simpa using flag_bound P (fun s => Sum.inl (s,a s)) _ hd
    (fun I s hi => unshifted P c d a I s hi (hmem s))

end NcCubic.Paper.Residual
