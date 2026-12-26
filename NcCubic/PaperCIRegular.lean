/- The local determinant identities give a regular covariant tensor
on the whole punctured cone. Its vanishing recovers the original
bivector entries on every chart. -/
module

public import NcCubic.PaperCIWeight
public import NcCubic.PaperCICoefficients
public import NcCubic.PaperCIDetection
public import NcCubic.PaperVanishingEuler
public import NcCubic.PaperVanishingClosed

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction.Compatible
open LowTwist LowTwist.Variety MvPolynomial
variable {r n p : ℕ} {Z : Variety r n} {f : Entries Z} (hf : Compatible f)
    (D : Orientation Z p)

theorem regular : Z.Regular (hf.form D) := by
  intro x
  obtain ⟨a,ha⟩ := Function.ne_iff.mp x.ne
  obtain ⟨e,he⟩ := exists_minor x
  let M := (minorMatrix Z.jac e).det
  obtain ⟨m,g,hg⟩ := clear_density D (δ ∘ e) f a
  refine ⟨X a^(m+1) * M,?_,?_⟩
  · rw [map_mul,map_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ ha) he
  have hh : (X a^(m+1) * M) • hf.form D = (X a : S r) • g.val := by
    funext s
    rw [smul_value,smul_value,map_mul,map_pow,eval_X,pow_succ',mul_assoc,mul_assoc]
    by_cases h : s.x.coord a = 0
    · simp [h]
    rw [← hg s h,hf.form_spec,pairing_minor]
  rw [hh]
  exact Submodule.smul_mem _ _ g.property

include hf in
theorem entries_eq_zero (hn : 3 ≤ n) (hs : 3 ≤ excess Z) (a j k : Idx r) :
    f a j k = 0 := by
  let D := orientation Z (p := n-2) (by omega)
  have hz := cone_vanishing (by omega) (by omega) (hf.form D)
    (hf.regular D) (hf.nonpositive D hs) (hf.alternating D) (hf.horizontal D)
  apply cEv_detect
  intro x ha _
  have hb (l : Idx r) : lift f x a ha l a = 0 := by simp [lift,hf.normalized]
  have he : lift f x a ha j k = 0 := by
    apply Adjunction.detect D (hf.admissible x a ha) ha hb _ j k
    intro v hv W
    let s : Z.Args (n-2) := ⟨x,v,fun l => (tangency x _).mpr (fun i => hv i l)⟩
    exact (hf.form_spec D s a ha W).trans (by rw [hz,Pi.zero_apply,mul_zero])
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)

end NcCubic.Paper.Adjunction.Compatible
