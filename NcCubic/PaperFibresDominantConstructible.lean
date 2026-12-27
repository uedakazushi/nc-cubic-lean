/- A constructible subset of affine space containing a complex neighbourhood
contains a dense principal open. We test all assertions on complex points. -/
module
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial Filter Topology
variable {I : Type}

/-- A nonempty Zariski dense principal open of the affine target chart. -/
def DenseOpen (p : (I → ℂ) → Prop) : Prop :=
  ∃ H : MvPolynomial I ℂ, H ≠ 0 ∧ (∃ z, eval z H ≠ 0) ∧
    (∀ z, eval z H ≠ 0 → p z) ∧
    ∀ Q : MvPolynomial I ℂ, (∀ z, eval z H ≠ 0 → eval z Q = 0) → Q = 0

theorem dense_principal {H : MvPolynomial I ℂ} (h : H ≠ 0) :
    ∀ Q : MvPolynomial I ℂ, (∀ z, eval z H ≠ 0 → eval z Q = 0) → Q = 0 := by
  intro Q hQ
  have he : H * Q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero]
    by_cases hz : eval z H = 0
    · rw [hz,zero_mul]
    · rw [hQ z hz,mul_zero]
  exact (mul_eq_zero.mp he).resolve_left h

theorem denseOpen_of_ne {p : (I → ℂ) → Prop} {H : MvPolynomial I ℂ}
    (h : H ≠ 0) (hp : ∀ z, eval z H ≠ 0 → p z) : DenseOpen p := by
  refine ⟨H,h,?_,hp,dense_principal h⟩
  by_contra! hn
  exact h (MvPolynomial.funext fun z => by rw [hn,map_zero])

theorem DenseOpen.mono {p q : (I → ℂ) → Prop} (h : DenseOpen p)
    (hp : ∀ z, p z → q z) : DenseOpen q := by
  obtain ⟨_,h,_,ha,_⟩ := h
  exact denseOpen_of_ne h fun z hz => hp z (ha z hz)

abbrev Spectrum (I : Type) := PrimeSpectrum (MvPolynomial I ℂ)
def closedPoint (z : I → ℂ) : Spectrum I :=
  ⟨RingHom.ker (eval z),RingHom.ker_isPrime _⟩

theorem closedPoint_mem (z : I → ℂ) (H : MvPolynomial I ℂ) :
    closedPoint z ∈ PrimeSpectrum.basicOpen H ↔ eval z H ≠ 0 := Iff.rfl

/-- Boolean combinations of opens are constant away from one hypersurface
on the irreducible target. This argument also covers dimension zero. -/
theorem dichotomy {S : Set (Spectrum I)} (h : IsConstructible S) :
    ∃ H : MvPolynomial I ℂ, H ≠ 0 ∧ ∃ b : Prop,
      ∀ z, eval z H ≠ 0 → (closedPoint z ∈ S ↔ b) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases he : ∃ z, closedPoint z ∈ U
    · obtain ⟨z,hz⟩ := he
      obtain ⟨_,⟨H,rfl⟩,hh,hi⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hU
      have hn := (closedPoint_mem z H).mp hh
      exact ⟨H,fun h0 => hn (by rw [h0,map_zero]),True,fun y hy =>
        iff_true_intro (hi ((closedPoint_mem y H).mpr hy))⟩
    · exact ⟨1,one_ne_zero,False,fun y _ => iff_false_intro fun hy => he ⟨y,hy⟩⟩
  | union _ _ _ _ h₁ h₂ =>
    obtain ⟨H,hH,b,hb⟩ := h₁
    obtain ⟨K,hK,c,hc⟩ := h₂
    refine ⟨H*K,mul_ne_zero hH hK,b ∨ c,?_⟩
    intro z hz
    rw [map_mul] at hz
    exact or_congr (hb z (left_ne_zero_of_mul hz)) (hc z (right_ne_zero_of_mul hz))
  | compl _ _ h =>
    obtain ⟨H,hH,b,hb⟩ := h
    exact ⟨H,hH,¬ b,fun z hz => not_congr (hb z hz)⟩

variable [Fintype I]

theorem eq_zero_of_eventually {H : MvPolynomial I ℂ} {z : I → ℂ}
    (hz : ∀ᶠ y in 𝓝 z, eval y H = 0) : H = 0 := by
  have ha : AnalyticOnNhd ℂ (fun y => eval y H) Set.univ := by
    intro x _
    clear hz
    induction H using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact analyticAt_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul,eval_X]
      exact hp.mul ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt x)
  have he : (fun y => eval y H) = (fun _ => (0:ℂ)) :=
    ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz
  exact MvPolynomial.funext fun x => by rw [map_zero]; exact congrFun he x

theorem contains_open {S : Set (Spectrum I)} (h : IsConstructible S)
    {z : I → ℂ} (hz : ∀ᶠ y in 𝓝 z, closedPoint y ∈ S) :
    DenseOpen (fun y => closedPoint y ∈ S) := by
  obtain ⟨H,hn,b,hb⟩ := dichotomy h
  apply denseOpen_of_ne hn
  have ht : b := by
    by_contra h0
    apply hn
    apply eq_zero_of_eventually (z := z)
    filter_upwards [hz] with y hy
    by_contra hh
    exact h0 ((hb y hh).mp hy)
  exact fun y hy => (hb y hy).mpr ht

end NcCubic.Paper.Fibres.Dominant
