/- Homogenize a chart equation to a weighted equation on the entire
punctured target cone. This yields an open condition independent of the
choice of representative of a weighted point. -/
module
public import NcCubic.PaperFibresDominantConstructible
public import NcCubic.PaperFibresChart
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial Log
variable {k m : ℕ} {I : Type}

def General (p : WeightedSpace k m → Prop) : Prop :=
  ∃ (d : ℕ) (H : MvPolynomial (Base k m) ℂ), 0 < d ∧ H.IsWeightedHomogeneous weight d ∧
    H ≠ 0 ∧ (∃ z : Values k m, z ≠ 0 ∧ eval z H ≠ 0) ∧
    (∀ z, eval z H ≠ 0 → ∃ hz : z ≠ 0, p (point z hz)) ∧
    ∀ Q : MvPolynomial (Base k m) ℂ, (∀ z, eval z H ≠ 0 → eval z Q = 0) → Q = 0

theorem homogenize (B : Chart k m I) (P : MvPolynomial I ℂ) :
    ∃ (n : ℕ) (H : MvPolynomial (Base k m) ℂ), H.IsWeightedHomogeneous weight (n * B.w) ∧
      ∀ z : Values k m, z B.pivot ≠ 0 → eval z H = z B.pivot ^ n * eval (B.ratios z) P := by
  have hpow (n : ℕ) :
      (X B.pivot ^ n : MvPolynomial (Base k m) ℂ).IsWeightedHomogeneous weight (n * B.w) := by
    simpa only [smul_eq_mul,B.weight_pivot] using
      (isWeightedHomogeneous_X ℂ weight B.pivot).pow n
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,by rw [zero_mul]; exact isWeightedHomogeneous_C _ _,?_⟩
    intro z _
    simp
  | add P Q hp hq =>
    obtain ⟨n,H,hH,he⟩ := hp
    obtain ⟨l,G,hG,hg⟩ := hq
    refine ⟨n+l,H*X B.pivot^l + X B.pivot^n*G,?_,?_⟩
    · rw [add_mul]
      exact (hH.mul (hpow l)).add ((hpow n).mul hG)
    · intro z hz
      rw [map_add,map_mul,map_mul,map_pow,map_pow,eval_X,he z hz,hg z hz,map_add,pow_add]
      ring
  | mul_X P i hp =>
    obtain ⟨n,H,hH,he⟩ := hp
    have hi : (X (B.slot i) : MvPolynomial (Base k m) ℂ).IsWeightedHomogeneous weight
        (B.d i * B.w) := by
      rw [mul_comm,← B.weight_slot]
      exact isWeightedHomogeneous_X _ _ _
    refine ⟨n + B.d i,H * X (B.slot i),by rw [add_mul]; exact hH.mul hi,?_⟩
    intro z hz
    rw [map_mul,eval_X,he z hz,map_mul,eval_X,pow_add]
    have h : z B.pivot ^ B.d i * B.ratios z i = z (B.slot i) :=
      mul_div_cancel₀ _ (pow_ne_zero _ hz)
    rw [← h]
    ring

theorem of_chart (B : Chart k m I) {p : WeightedSpace k m → Prop}
    (hp : DenseOpen (fun y => p (B.inclusion y))) :
    General (fun b => b ∈ Set.range B.inclusion ∧ p b) := by
  obtain ⟨P,_,⟨y,hy⟩,ha,_⟩ := hp
  obtain ⟨n,H,hH,he⟩ := homogenize B P
  let G : MvPolynomial (Base k m) ℂ := X B.pivot * H
  have hg : eval (B.sectionValues y) G ≠ 0 := by
    have hv : B.sectionValues y B.pivot ≠ 0 := by simp
    simpa only [G,map_mul,eval_X,he _ hv,B.sectionValues_pivot,
      B.ratios_sectionValues,one_pow,one_mul] using hy
  have hn : G ≠ 0 := fun h => hg (by rw [h,map_zero])
  refine ⟨B.w + n * B.w,G,Nat.add_pos_left B.pos _,?_,hn,
    ⟨_,B.sectionValues_ne y,hg⟩,?_,?_⟩
  · simpa only [B.weight_pivot] using (isWeightedHomogeneous_X ℂ weight B.pivot).mul hH
  · intro z hz
    unfold G at hz
    rw [map_mul,eval_X] at hz
    have h0 := left_ne_zero_of_mul hz
    have h1 : z ≠ 0 := fun h => h0 (congrFun h _)
    have h2 := right_ne_zero_of_mul hz
    rw [he z h0] at h2
    refine ⟨h1,(B.inclusion_range z h1).mpr h0,?_⟩
    rw [← B.inclusion_ratios h0 h1]
    exact ha _ (right_ne_zero_of_mul h2)
  · exact dense_principal hn

end NcCubic.Paper.Fibres.Dominant
