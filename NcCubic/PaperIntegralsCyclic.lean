/- In each block the tangent space of the fixed affine level is at most
two-dimensional at a regular point. The following cyclic calculation
isolates the cancellation needed for closedness. -/
module
public import NcCubic.PaperIntegralsForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module Matrix
variable {k m : ℕ}

theorem cyclic_triple (u v w a : Triple) :
    (a ⬝ᵥ (w ⨯₃ v)) • u - (a ⬝ᵥ (w ⨯₃ u)) • v + (a ⬝ᵥ (v ⨯₃ u)) • w =
      - (u ⬝ᵥ (v ⨯₃ w)) • a := by
  funext j
  simp only [cross_apply,vec3_dotProduct,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Matrix.cons_val,smul_eq_mul]
  fin_cases j <;> simp only [Fin.reduceFinMk] <;> ring

theorem cyclic_triple_zero (g u v w : Triple) (i : Fin 3) (hg : g ≠ 0)
    (hu : g ⬝ᵥ u = 0) (hv : g ⬝ᵥ v = 0) (hw : g ⬝ᵥ w = 0) :
    (w ⨯₃ v) i • u - (w ⨯₃ u) i • v + (v ⨯₃ u) i • w = 0 := by
  have he : u ⬝ᵥ (v ⨯₃ w) = 0 := by
    obtain ⟨b,rfl⟩ := (show w ∈ (crossProduct g).range from (cross_range hg).symm ▸
      (show w ∈ (form g).ker from hw))
    rw [cross_cross_eq_smul_sub_smul',hv,zero_smul,sub_zero,dotProduct_smul,
      dotProduct_comm u g,hu,smul_zero]
  simpa [he] using cyclic_triple u v w (Pi.single i 1)

def cyclic (s : Fin k) (i : Fin 3) (v : Fin 3 → Space k m) : Space k m :=
  area m s i ((0 : Fin 3).removeNth v) • v 0 -
  area m s i ((1 : Fin 3).removeNth v) • v 1 +
  area m s i ((2 : Fin 3).removeNth v) • v 2

theorem cyclic_block {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {x : Space k m} (s : Fin k) (i : Fin 3) (hg : grad F x s ≠ 0)
    (v : Fin 3 → Space k m) (hv : ∀ l, v l ∈ Vertical f x) :
    block (cyclic s i v) s = 0 := by
  have ht (l : Fin 3) := ((dvalues_zero_iff hsum x (v l)).mp (hv l)).2 s
  have hh := cyclic_triple_zero _ _ _ _ i hg (ht 0) (ht 1) (ht 2)
  simp only [cyclic,area_apply]
  exact hh

theorem cyclic_center {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {x : Space k m} (s : Fin k) (i : Fin 3) (v : Fin 3 → Space k m)
    (hv : ∀ l, v l ∈ Vertical f x) (j : Fin m) :
    cyclic s i v (.inr j) = 0 := by
  have ht (l : Fin 3) := ((dvalues_zero_iff hsum x (v l)).mp (hv l)).1 j
  simp [cyclic,ht]

theorem factor_constant {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (s : Fin k) (i : Fin 3)
    (x v : Space k m) (hv : block v s = 0) (hc : ∀ j, v (.inr j) = 0) (t : ℂ) :
    factor F s i (x + t • v) = factor F s i x := by
  have hsame : (x + t • v) ∘ blockVariable s = x ∘ blockVariable s := by
    funext j
    cases j with
    | inl a =>
      have h : v (.inl (s,a)) = 0 := congrFun hv a
      simp [blockVariable,h]
    | inr j => simp [blockVariable,hc]
  have hp : pderiv (.inl (s,i)) (part f s) =
      rename (blockVariable s) (pderiv (.inl i) (f s)) :=
    pderiv_rename (PolynomialBlocks.blockVariable_injective s) (.inl i) (f s)
  simp only [factor,grad_eq hsum,hp,eval_rename,hsame]

theorem factor_derivative_zero {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {s : Fin k} {i : Fin 3}
    {x : Space k m} (h : grad F x s i ≠ 0)
    (v : Fin 3 → Space k m) (hv : ∀ l, v l ∈ Vertical f x) :
    fderiv ℂ (factor F s i) x (cyclic s i v) = 0 := by
  have hg : grad F x s ≠ 0 := fun he => h (congrFun he i)
  have he : factor F s i ∘ (fun t : ℂ => x + t • cyclic s i v) =
      fun _ => factor F s i x :=
    funext (factor_constant hsum s i _ _ (cyclic_block hsum s i hg v hv)
      (cyclic_center hsum s i v hv))
  have hd := (factor_analytic h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_hasDerivAt x (cyclic s i v)) (by simp)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end NcCubic.Paper.Integrals
