/- For the Fermat form, the mixed second derivatives of F(Az)=c F(z)
vanish. Substitution by the inverse turns this into the vanishing of
all products of two distinct entries of each row of A. -/
module
public import NcCubic.PaperFixedAction
public import NcCubic.PaperFermatEquation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Family ProjectiveAut MvPolynomial
variable {N : ℕ}

def equation (N : ℕ) : Equation N ℂ :=
  ⟨cubic N,homogeneous N,(smooth_iff_isolated _).mpr (isolated N)⟩

abbrev Aut (N : ℕ) := group (equation N)

theorem mixed {i j : Fin N} (hij : i ≠ j) :
    pderiv j (pderiv i (cubic N)) = 0 := by
  have ht : pderiv j (3 : Form N ℂ) = 0 := by rw [← map_ofNat C,pderiv_C]
  simp [derivative,ht,pderiv_X,hij]

theorem mixed_transform (g : GLN N ℂ) (i j : Fin N) :
    transform g (pderiv j (pderiv i (transform g⁻¹ (cubic N)))) =
      ∑ a, (6 * X a * C (g.val a j)) * C (g.val a i) := by
  have ht : pderiv j (3 : Form N ℂ) = 0 := by rw [← map_ofNat C,pderiv_C]
  have he (a : Fin N) : transform g (linearForm g.val a) = X a := by
    have hw := DFunLike.congr_fun (transform_mul g g⁻¹) (X a)
    rw [mul_inv_cancel,transform_one,AlgHom.id_apply,AlgHom.comp_apply,
      transform_X,inv_inv] at hw
    exact hw.symm
  rw [transform_deriv,inv_inv]
  simp only [derivative,map_mul,map_ofNat,map_pow,transform_X,inv_inv,map_sum,map_add,map_zero,pderiv_mul,
    ht,pderiv_C,pderiv_pow,linearForm_deriv,transform_C,he,Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem mixed_zero (g : Change N ℂ) (hg : g ∈ stabilizer (equation N)) {i j : Fin N}
    (hij : i ≠ j) (a : Fin N) : g.1.val a i * g.1.val a j = 0 := by
  have h : transform g.1⁻¹ (cubic N) = C (g.2 : ℂ) * cubic N := by
    rw [transform,inv_inv]
    exact (mem_stabilizer_iff _ _).mp hg
  have hw := mixed_transform g.1 i j
  rw [h,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_mul,pderiv_C,mixed hij,zero_mul,
    mul_zero,zero_add,map_zero] at hw
  have he := congrArg (eval (Pi.single a 1)) hw
  simp only [map_zero,map_sum,map_mul,map_ofNat,eval_C,eval_X] at he
  rw [Finset.sum_eq_single a] at he
  · simp only [Pi.single_eq_same,mul_one] at he
    linear_combination -(1/6 : ℂ) * he
  · intro b _ hb
    simp [hb]
  · simp

theorem row_exists (g : GLN N ℂ) (i : Fin N) : ∃ j, g.val i j ≠ 0 := by
  by_contra! h
  have hi := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) g.val_inv
  simp [Matrix.mul_apply,h] at hi

theorem col_exists (g : GLN N ℂ) (j : Fin N) : ∃ i, g.val i j ≠ 0 := by
  by_contra! h
  have hj := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j j) g.inv_val
  simp [Matrix.mul_apply,h] at hj

theorem monomial (g : Change N ℂ) (hg : g ∈ stabilizer (equation N)) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j, g.1.val i j ≠ 0 ↔ i = σ j := by
  choose f hf using row_exists g.1
  have he (i j : Fin N) : g.1.val i j ≠ 0 ↔ f i = j :=
    ⟨fun h => Classical.byContradiction fun hn => mul_ne_zero (hf i) h (mixed_zero g hg hn i),
      by rintro rfl; exact hf i⟩
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := col_exists g.1 j
    exact ⟨i,(he i j).mp hi⟩
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs)
  exact ⟨e.symm,fun i j => (he i j).trans e.eq_symm_apply.symm⟩

end NcCubic.Paper.Fermat.Symmetry
