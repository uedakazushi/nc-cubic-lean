/- At a dominant point in characteristic zero, two independent regular
parameters have independently prescribable first derivatives. -/
module
public import NcCubic.PaperZeroCIDifferentials
public import StacksFrontier.RingTheory.NoetherNormalization.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open KaehlerDifferential MvPolynomial
variable {K : Type} [Field K] [Algebra ℂ K]

theorem partials {n : ℕ} (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K) (hφ : Function.Injective φ)
    (i : Fin n) : ∃ d : Derivation ℂ K K, ∀ j, d (φ (X j)) = if i = j then 1 else 0 := by
  let v := fun j => D ℂ K (φ (X j))
  have hi : Function.Injective (Finsupp.linearCombination K v) := ResidualZero.independent_D φ hφ
  obtain ⟨s,hs⟩ := (Finsupp.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨linearMapEquivDerivation ℂ K ((Finsupp.lapply i).comp s),?_⟩
  intro j
  have h := LinearMap.congr_fun hs (Finsupp.single j 1)
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
    LinearMap.id_apply] at h
  change s (v j) i = _
  rw [h,Finsupp.single_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem independent {A : Type} [CommRing A] [Nontrivial A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (φ : A →ₐ[ℂ] K) (hφ : Function.Injective φ)
    (hdim : 2 ≤ ringKrullDim A) :
    ∃ (a b : A) (d e : Derivation ℂ K K),
      d (φ a) = 1 ∧ d (φ b) = 0 ∧ e (φ a) = 0 ∧ e (φ b) = 1 := by
  obtain ⟨n,g,hg,hi,-⟩ := noether_normalization_global (k := ℂ) (T := A)
  have hn : 2 ≤ n := by
    rw [← hg] at hdim
    exact_mod_cast hdim
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨d,hd⟩ := partials (φ.comp g) (hφ.comp hi) i
  obtain ⟨e,he⟩ := partials (φ.comp g) (hφ.comp hi) j
  refine ⟨g (X i),g (X j),d,e,?_,?_,?_,?_⟩
  · exact (hd i).trans (ite_eq_left rfl)
  · exact (hd j).trans (ite_eq_right hij)
  · exact (he i).trans (ite_eq_right hij.symm)
  · exact (he j).trans (ite_eq_left rfl)

end NcCubic.Paper.Homogeneous
