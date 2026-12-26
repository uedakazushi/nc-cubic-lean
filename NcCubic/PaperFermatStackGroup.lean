/- The full projective stabilizer of the Fermat hypersurface. Dividing
a monomial matrix by any one of its nonzero entries leaves a row of
cube roots of unity. -/
module
public import NcCubic.PaperFermatStackFactor

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Family ProjectiveAut MvPolynomial
variable {N : ℕ}

theorem cube_sum (g : Change N ℂ) (hg : g ∈ stabilizer (equation N)) (j : Fin N) :
    ∑ i, g.1.val i j ^ 3 = (g.2 : ℂ) := by
  have h : aeval (linearForm g.1.val) (cubic N) = C (g.2 : ℂ) * cubic N :=
    (mem_stabilizer_iff _ _).mp hg
  have he := congrArg (eval (Pi.single j 1)) h
  simp [cubic,linearForm,Pi.single_apply,mul_ite,ite_pow] at he
  exact he

theorem cube_eq (g : Change N ℂ) (hg : g ∈ stabilizer (equation N))
    (σ : Perm N) (hσ : ∀ i j, g.1.val i j ≠ 0 ↔ i = σ j) (i : Fin N) :
    g.1.val i (σ.symm i) ^ 3 = (g.2 : ℂ) := by
  rw [← cube_sum g hg (σ.symm i),Finset.sum_eq_single i]
  · intro j _ hj
    have h : g.1.val j (σ.symm i) = 0 := by
      by_contra he
      exact hj (((hσ _ _).mp he).trans (σ.apply_symm_apply _))
    rw [h,zero_pow (by decide)]
  · simp

theorem decomposition (hN : 0 < N) (p : Aut N) : ∃ z σ, normalized z σ = p := by
  let g := lift (equation N) p
  have hg : g ∈ stabilizer (equation N) := lift_mem _ _
  obtain ⟨σ,hσ⟩ := monomial g hg
  let d (i : Fin N) : ℂˣ :=
    Units.mk0 (g.1.val i (σ.symm i)) ((hσ _ _).mpr (σ.apply_symm_apply _).symm)
  have hd (i : Fin N) : d i ^ 3 = g.2 := Units.ext (cube_eq g hg σ hσ i)
  let r := d ⟨0,hN⟩
  have hr : r ^ 3 = g.2 := hd _
  let z (i : Fin N) : μ₃ := ⟨d i / r,(mem_rootsOfUnity _ _).mpr
    (by rw [div_pow,hd,hr,div_eq_mul_inv,mul_inv_cancel])⟩
  refine ⟨z,σ,Subtype.ext (Eq.trans ?_ (project_lift _ p))⟩
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨r,Units.ext ?_⟩
  ext i j
  rw [scalar_right]
  change matrix z σ i j * (r : ℂ) = g.1.val i j
  by_cases h : i = σ j
  · rw [matrix_apply,ite_eq_left h]
    have he : value (z i) * (r : ℂ) = (d i : ℂ) := congrArg Units.val (div_mul_cancel (d i) r)
    rw [he]
    change g.1.val i (σ.symm i) = g.1.val i j
    rw [σ.symm_apply_eq.mpr h]
  · have h0 : g.1.val i j = 0 := by
      by_contra hn
      exact h ((hσ _ _).mp hn)
    rw [matrix_apply,ite_eq_right h,zero_mul,h0]

theorem monomialMap_surjective (hN : 0 < N) : Function.Surjective (monomialMap hN) := by
  intro p
  obtain ⟨z,σ,rfl⟩ := decomposition hN p
  exact ⟨element z σ,monomialMap_element hN _ _⟩

def groupEquiv (hN : 0 < N) : Aut N ≃* Monomial N :=
  (MulEquiv.ofBijective (monomialMap hN)
    ⟨monomialMap_injective hN,monomialMap_surjective hN⟩).symm

theorem groupEquiv_normalized (hN : 0 < N) (z : Diagonal N) (σ : Perm N) :
    groupEquiv hN (normalized z σ) = element z σ :=
  (groupEquiv hN).eq_symm_apply.mp (monomialMap_element hN _ _).symm

end NcCubic.Paper.Fermat.Symmetry
