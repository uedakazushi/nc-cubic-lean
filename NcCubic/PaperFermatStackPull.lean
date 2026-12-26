/- The universal coordinates of the trivector transform by the same
permutation and by invertible scalar factors. -/
module
public import NcCubic.PaperFermatStackGroup
public import NcCubic.PaperFermatOpen
public import NcCubic.PaperFixedScheme
public import NcCubic.PaperFixedGroupoid

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Family ProjectiveAut MvPolynomial
variable {N : ℕ}

def factor (z : Diagonal N) (σ : Perm N) (i : Triple N) : ℂ :=
  value (z (σ (i 0))) * value (z (σ (i 1))) * value (z (σ (i 2)))

theorem factor_ne (z : Diagonal N) (σ : Perm N) (i : Triple N) : factor z σ i ≠ 0 :=
  mul_ne_zero (mul_ne_zero (value_ne _) (value_ne _)) (value_ne _)

theorem pull_coordinate (hN : 0 < N) (z : Diagonal N) (σ : Perm N) (i : Triple N) :
    pull (equation N) (normalized z σ) (u (σ ∘ i)) = C (factor z σ i) * u i := by
  rw [pull_of_lift _ hN _ (preserves z σ) rfl]
  let g : Change N ℂ := (linear z σ,1)
  let k := Change.base (C : ℂ →+* Param N) g
  have h (a b : Fin N) :
      k.1.val (σ a) b = if a = b then C (value (z (σ a))) else 0 := by
    change C (matrix z σ (σ a) b) = _
    by_cases hab : a = b <;> simp [matrix_apply,hab]
  have hc : (k.2⁻¹ : (Param N)ˣ).val = 1 := by simp [k,g,Change.base]
  have he := congrFun (congrFun (congrFun (Change.pull_ordered g)
    (σ (i 0))) (σ (i 1))) (σ (i 2))
  refine Eq.trans he ?_
  change JacobiEquations.ordered (Change.tensor k (Change.genericTensor N ℂ))
    (σ (i 0)) (σ (i 1)) (σ (i 2)) = _
  simp only [Change.tensor,ordered_smul,hc,one_mul,ordered_transform,Change.generic_ordered,h,
    ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [factor,map_mul,map_mul]
  rfl

theorem pull_mem (hN : 0 < N) (z : Diagonal N) (σ : Perm N) (i : Triple N)
    (ρ : Partition N) :
    pull (equation N) (normalized z σ) (u (σ ∘ i)) ∈ coneIdeal ρ ↔ u i ∈ coneIdeal ρ := by
  rw [pull_coordinate hN]
  have hu := (isUnit_iff_ne_zero.mpr (factor_ne z σ i)).map
    (C : ℂ →+* Param N)
  exact (coneIdeal ρ).unit_mul_mem_iff_mem hu

def homeomorphs (hN : 0 < N) :
    Aut N →* (PrimeSpectrum (Fixed N) ≃ₜ PrimeSpectrum (Fixed N)) :=
  SchemeOrbit.underlying (ProjectiveAut.Poisson (equation N)) (act (equation N) hN)

theorem homeomorphs_apply (hN : 0 < N) (p : Aut N) (x : PrimeSpectrum (Fixed N)) :
    homeomorphs hN p x = PrimeSpectrum.comap (action (equation N) p).toRingEquiv.toRingHom x := rfl

theorem pull_locus (hN : 5 ≤ N) (p : Aut N) {ρ τ : Partition N}
    (h : homeomorphs (show 0 < N by omega) p '' locus hN ρ = locus hN τ) (f : Param N) :
    pull (equation N) p f ∈ coneIdeal ρ ↔ f ∈ coneIdeal τ := by
  have he (q : Partition N) (b : Param N) : b ∈ coneIdeal q ↔
      ∀ x ∈ locus hN q, fixedQuotient N b ∈ x.asIdeal := by
    rw [← component_mem hN]
    exact ⟨fun h _ hx => hx h,fun h => h ⟨component hN q,inferInstance⟩ (Set.Subset.refl _)⟩
  rw [he,he,← h,Set.forall_mem_image]
  rfl

end NcCubic.Paper.Fermat.Symmetry
