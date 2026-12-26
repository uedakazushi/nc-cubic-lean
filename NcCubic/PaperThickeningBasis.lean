/- Squarefree monomials in the transverse algebra of the Fermat example. -/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public noncomputable section
namespace NcCubic.Paper.FermatThickening
open MvPolynomial

variable (R : Type*) [CommRing R] (σ : Type*)

/-- The truncated polynomial algebra in which each variable squares to zero. -/
def squares : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range (fun i : σ => X i ^ 2))

abbrev Transverse := MvPolynomial σ R ⧸ squares R σ

variable {R σ}

theorem mem_squares {p : MvPolynomial σ R} :
    p ∈ squares R σ ↔ ∀ d ∈ p.support, ∃ i, 2 ≤ d i := by
  have he : Set.range (fun i : σ => (X i : MvPolynomial σ R) ^ 2) =
      (fun s => monomial s (1 : R)) '' Set.range (fun i : σ => Finsupp.single i 2) := by
    simp only [← Set.range_comp, Function.comp_def, X_pow_eq_monomial]
  rw [squares, he, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

variable [Fintype σ]

def exponent (e : σ → Fin 2) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (e i).val

@[simp] theorem exponent_apply (e : σ → Fin 2) (i : σ) : exponent e i = (e i).val := by
  simp [exponent]

theorem exponent_injective : Function.Injective (exponent (σ := σ)) := by
  intro e f h
  funext i
  apply Fin.ext
  simpa using DFunLike.congr_fun h i

theorem squarefree_coeff_criterion {p : MvPolynomial σ R} :
    p ∈ squares R σ ↔ ∀ e : σ → Fin 2, p.coeff (exponent e) = 0 := by
  rw [mem_squares]
  constructor
  · intro h e
    by_contra hne
    obtain ⟨i, hi⟩ := h _ (mem_support_iff.mpr hne)
    rw [exponent_apply] at hi
    exact (e i).isLt.not_ge hi
  · intro h d hd
    by_contra! hlt
    let e : σ → Fin 2 := fun i => ⟨d i, hlt i⟩
    have he : exponent e = d := by ext i; simp [e]
    exact (mem_support_iff.mp hd) (he ▸ h e)

variable [DecidableEq σ]

def expandSquarefree (c : (σ → Fin 2) → R) : MvPolynomial σ R :=
  ∑ e, monomial (exponent e) (c e)

theorem coeff_expand (c : (σ → Fin 2) → R) (e : σ → Fin 2) :
    (expandSquarefree c).coeff (exponent e) = c e := by
  simp [expandSquarefree, coeff_monomial, exponent_injective.eq_iff]

variable (R σ)

def squarefreeMap : ((σ → Fin 2) → R) →ₗ[R] Transverse R σ where
  toFun c := Ideal.Quotient.mkₐ R _ (expandSquarefree c)
  map_add' c d := by simp [expandSquarefree, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [expandSquarefree, Pi.smul_apply, RingHom.id_apply, map_smul]
    rw [← Finset.smul_sum, map_smul]

def squarefreeEquiv : ((σ → Fin 2) → R) ≃ₗ[R] Transverse R σ := by
  apply LinearEquiv.ofBijective (squarefreeMap R σ)
  constructor
  · intro c d h
    change Ideal.Quotient.mk (squares R σ) (expandSquarefree c) =
      Ideal.Quotient.mk _ (expandSquarefree d) at h
    rw [Ideal.Quotient.eq, squarefree_coeff_criterion] at h
    funext e
    simpa [coeff_sub, coeff_expand, sub_eq_zero] using h e
  · intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨fun e => p.coeff (exponent e), ?_⟩
    apply Ideal.Quotient.eq.mpr
    rw [squarefree_coeff_criterion]
    intro e
    rw [coeff_sub, coeff_expand, sub_self]

/-- A basis valid over any base, including the hypersurface inside the center. -/
def transverseBasis : Module.Basis (σ → Fin 2) R (Transverse R σ) :=
  (Pi.basisFun R _).map (squarefreeEquiv R σ)

abbrev Active (k : ℕ) := Fin k × Fin 3

theorem bit_count (k : ℕ) : Fintype.card (Active k → Fin 2) = 8 ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_comm, Nat.pow_mul]

theorem transverse_rank [Nontrivial R] (k : ℕ) :
    Module.finrank R (Transverse R (Active k)) = 8 ^ k := by
  rw [Module.finrank_eq_card_basis (transverseBasis R _), bit_count]

theorem transverse_length (K : Type*) [Field K] (k : ℕ) :
    Module.length K (Transverse K (Active k)) = 8 ^ k := by
  let := Module.Finite.of_basis (transverseBasis K (Active k))
  rw [Module.length_eq_finrank, transverse_rank]
  simp


section fiber
variable (K : Type*) [Field K] (τ : Type*)

/-- Origin of the transverse scheme. -/
def augmentation : Transverse K τ →+* K := by
  have hk : squares K τ ≤ RingHom.ker constantCoeff := by
    rw [squares, Ideal.span_le, Set.range_subset_iff]
    intro i
    simp [RingHom.mem_ker]
  exact Ideal.Quotient.lift _ constantCoeff fun _ h => RingHom.mem_ker.mp (hk h)

theorem reduced_factor {L : Type*} [CommRing L] [IsReduced L]
    (f : Transverse K τ →+* L) (p : MvPolynomial τ K) :
    f (Ideal.Quotient.mk _ p) = f (Ideal.Quotient.mk _ (C (constantCoeff p))) := by
  let q := Ideal.Quotient.mk (squares K τ)
  have h : f.comp q = ((f.comp q).comp C).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      have hz : q (X i) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨i,rfl⟩
      simp [eq_zero_of_pow_eq_zero (show f (q (X i)) ^ 2 = 0 by rw [← map_pow, hz, map_zero])]
  exact DFunLike.congr_fun h p

theorem transverse_local : IsLocalRing (Transverse K τ) := by
  have hmax := RingHom.ker_isMaximal_of_surjective (augmentation K τ)
    (fun c => ⟨Ideal.Quotient.mk _ (C c), by simp [augmentation]⟩)
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨_, hmax, fun I hI => (hmax.eq_of_le hI.ne_top ?_).symm⟩
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp : constantCoeff p = 0 := hx
  let _ : I.IsMaximal := hI
  have hr := reduced_factor K τ (L := Transverse K τ ⧸ I) (Ideal.Quotient.mk I) p
  rw [← Ideal.Quotient.eq_zero_iff_mem, hr, hp, map_zero, map_zero, map_zero]

open IsLocalRing in
theorem transverse_artin_length (k : ℕ) :
    Module.length (Transverse K (Active k)) (Transverse K (Active k)) = 8 ^ k := by
  let T := Transverse K (Active k)
  let := transverse_local K (Active k)
  have hsurj : Function.Surjective (algebraMap K (ResidueField T)) := by
    intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨constantCoeff p, (reduced_factor _ _ (residue T) p).symm⟩
  have h := IsLocalRing.length_restrictScalars K T T
  have hd : Module.length (ResidueField K) (ResidueField T) = 1 := by
    rw [← Module.length_eq_of_surjective (M := ResidueField T)
      (show Function.Surjective (algebraMap K (ResidueField K)) from residue_surjective),
      Module.length_eq_of_surjective (M := ResidueField T) hsurj, Module.length_eq_one]
  rw [hd, mul_one] at h
  exact h.symm.trans (transverse_length K k)

end fiber

end NcCubic.Paper.FermatThickening
