/- Projective degree from finite differences of the actual Hilbert function.
A regular section of degree d multiplies the multiplicity by d. -/
module

public import NcCubic.PaperCoverDimension
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import StacksFrontier.RingTheory.MvPolynomial.HomogeneousBasis

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

def forward : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, n => f n
  | k+1, f, n => forward k f (n+1) - forward k f n

theorem forward_choose (k a n : ℕ) :
    forward k (fun m => ((a + k + m).choose m : ℤ)) n =
      ((a + k + n).choose (n+k) : ℤ) := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    rw [forward, show a + (k + 1) = a + 1 + k by omega, ih, ih,
      show n + 1 + k = n + k + 1 by omega, ← Nat.add_assoc _ n 1,
      Nat.choose_succ_succ, Nat.cast_add]
    abel

theorem forward_sub {f g : ℕ → ℤ} {d : ℕ} (h : ∀ n, g (n+d) = f (n+d) - f n)
    (k n : ℕ) :
    forward k g (n+d) = forward k f (n+d) - forward k f n := by
  induction k generalizing n with
  | zero => exact h n
  | succ k ih =>
    simp only [forward, show n+d+1 = n+1+d by omega, ih]
    abel

theorem forward_const {f : ℕ → ℤ} {e : ℤ} {k N : ℕ} (h : ∀ n ≥ N, forward (k+1) f n = e)
    (n : ℕ) (hn : N ≤ n) (d : ℕ) :
    forward k f (n+d) - forward k f n = d * e := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := h (n+d) (by omega)
    rw [forward] at hs
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul, ← ih, ← hs]
    abel

variable {σ : Type}

/-- Projective degree in dimension k, i.e., the eventual value of the k-th
forward difference of the Hilbert function. This is k! times the leading
coefficient of the degree-k Hilbert polynomial. -/
def HasDegree (I : Ideal (MvPolynomial σ ℂ)) (k e : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, forward k (fun m => (hilbert I m : ℤ)) n = e

variable [Fintype σ]

/- Counting argument adapted from the pinned StacksFrontier
AlgebraicGeometry/Curves/PlaneCurveGenus.lean (Apache-2.0). -/
theorem ambient_finrank (σ : Type) [Fintype σ] (n : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule σ ℂ n) = (Fintype.card σ + n - 1).choose n := by
  classical
  have h : {m : σ →₀ ℕ | m.degree = n} = ↑((Finset.univ : Finset σ).finsuppAntidiag n) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [Module.finrank_eq_nat_card_basis (basisHomogeneousSubmodule σ ℂ n),
    Nat.card_coe_set_eq, h, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ]

theorem hilbert_bot (n : ℕ) :
    hilbert (⊥ : Ideal (MvPolynomial σ ℂ)) n = (Fintype.card σ + n - 1).choose n := by
  rw [← ambient_finrank σ]
  let f := ((⊥ : Ideal (MvPolynomial σ ℂ)).restrictScalars ℂ).mkQ
  have hi : Function.Injective f := (AlgEquiv.quotientBot ℂ (MvPolynomial σ ℂ)).symm.injective
  exact (Submodule.equivMapOfInjective f hi (homogeneousSubmodule σ ℂ n)).finrank_eq.symm

theorem hasDegree_bot {k : ℕ} (hs : Fintype.card σ = k+1) :
    HasDegree (⊥ : Ideal (MvPolynomial σ ℂ)) k 1 := by
  refine ⟨0, fun n _ => ?_⟩
  have he : (fun m => (hilbert (⊥ : Ideal (MvPolynomial σ ℂ)) m : ℤ)) =
      (fun m => ((0 + k + m).choose m : ℤ)) := by
    funext m
    rw [hilbert_bot, hs, show k+1+m-1 = 0+k+m by omega]
  rw [he, forward_choose, Nat.zero_add, Nat.add_comm k n, Nat.choose_self]

theorem HasDegree.section_regular {I : Ideal (MvPolynomial σ ℂ)} {a : MvPolynomial σ ℂ}
    {k e d : ℕ} (h : HasDegree I (k+1) e)
    (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ))
    (ha : a.IsHomogeneous d) (hreg : ∀ y, a*y ∈ I → y ∈ I) :
    HasDegree (I ⊔ Ideal.span {a}) k (e*d) := by
  obtain ⟨N,hN⟩ := h
  have hstep (n : ℕ) :
      (hilbert (I ⊔ Ideal.span {a}) (n+d) : ℤ) = hilbert I (n+d) - (hilbert I n : ℤ) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    exact congrArg Nat.cast (by simpa using hilbert_step hI ha hreg (n+d))
  refine ⟨N+d, fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  rw [Nat.add_comm d m, forward_sub (f := fun n => (hilbert I n : ℤ)) hstep,
    forward_const hN m (by omega), Nat.cast_mul, mul_comm]

/-- Simultaneously records the homogeneous equations, their degrees, and
regularity in the full homogeneous coordinate ring. -/
def CompleteIntersection (I : GrIdeal σ) (ds : List ℕ) : Prop :=
  ∃ fs : List (MvPolynomial σ ℂ × ℕ),
    fs.map Prod.snd = ds ∧
    (∀ a ∈ fs, 0 < a.2 ∧ a.1.IsHomogeneous a.2) ∧
    Ideal.ofList (fs.map Prod.fst) = I.toIdeal ∧
    RingTheory.Sequence.IsRegular (MvPolynomial σ ℂ) (fs.map Prod.fst)

theorem degree_of_regular (fs : List (MvPolynomial σ ℂ × ℕ)) {k : ℕ}
    (hfs : ∀ a ∈ fs, 0 < a.2 ∧ a.1.IsHomogeneous a.2)
    (hreg : IsWeaklyRegular (MvPolynomial σ ℂ) (fs.map Prod.fst))
    (hcard : Fintype.card σ = fs.length + k + 1) :
    HasDegree (Ideal.ofList (fs.map Prod.fst)) k (fs.map Prod.snd).prod := by
  induction fs using List.reverseRecOn generalizing k with
  | nil =>
    simpa using hasDegree_bot (σ := σ) (k := k) (by simpa using hcard)
  | append_singleton fs a ih =>
    simp only [List.map_append, List.map_singleton, Ideal.ofList_append,
      Ideal.ofList_singleton, List.prod_append, List.prod_singleton] at hreg ⊢
    have hfs' := fun t (ht : t ∈ fs) => hfs t (by simp [ht])
    have hreg' := ((isWeaklyRegular_append_iff _ _ _).mp hreg).1
    have hc := ih (k := k+1) hfs' hreg' (by simp only [List.length_append, List.length_singleton]
                                                  at hcard; omega)
    refine hc.section_regular (homogeneous_of_list _ ?_) (hfs a (by simp)).2 (regular_step hreg)
    intro f hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact ⟨_, (hfs' t ht).2⟩

theorem CompleteIntersection.degree {I : GrIdeal σ} {ds : List ℕ} {k : ℕ}
    (h : CompleteIntersection I ds) (hcard : Fintype.card σ = ds.length + k + 1) :
    HasDegree I.toIdeal k ds.prod := by
  obtain ⟨fs,rfl,hh,he,hr⟩ := h
  rw [← he]
  exact degree_of_regular fs hh hr.toIsWeaklyRegular (by simpa using hcard)

theorem quadrics_ci {α τ : Type} [Fintype α] [Fintype τ]
    (e : α ⊕ τ ≃ σ) (g : α → MvPolynomial σ ℂ) (h : IsQuadraticFamily e g) :
    CompleteIntersection (quadricsIdeal g h.1) (List.replicate (Fintype.card α) 2) := by
  refine ⟨(enumerate α).map (fun i => (g i,2)), ?_, ?_, ?_, ?_⟩
  · simp [Function.comp_def]
  · intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨show 0 < 2 by decide, h.1 i⟩
  · simp only [List.map_map, Function.comp_def]
    exact ideal_enumerate g
  · simpa [Function.comp_def] using regular_quadrics e g h

end NcCubic.Paper.CriticalCover
