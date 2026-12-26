/- Koszul exactness on the entire affine cone and each of its
finite-order thickenings. -/
module
public import NcCubic.PolarDepthKoszul
public import NcCubic.PolarCone
public import NcCubic.PaperVanishingDepth
public import StacksFrontier.RingTheory.Depth.AlgebraMap
public import StacksFrontier.RingTheory.MvPolynomial.VariablesRegular

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial
variable {N : ℕ} {ι : Type}
abbrev S (N : ℕ) := CubicPolynomial N
abbrev origin (N : ℕ) : Ideal (S N) := Ideal.span (Set.range X)
abbrev rel (f : S N) : Ideal (S N) := Ideal.span {f}
abbrev R (f : S N) := S N ⧸ rel f
abbrev red (f : S N) := Ideal.Quotient.mk (rel f)
abbrev point (f : S N) : Ideal (R f) := (origin N).map (red f)

theorem zero_iff (f p : S N) : red f p = 0 ↔ f ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem red_self (f : S N) : red f f = 0 := (zero_iff f _).mpr dvd_rfl

theorem depth (hN : 5 ≤ N) {f : S N} (hf : f ≠ 0) (hm : f ∈ origin N) :
    4 ≤ Module.depth (R f) (point f) (R f) := by
  have hv : (↑N : ℕ∞) ≤ Module.depth (S N) (origin N) (S N) := by
    cases N with
    | zero => omega
    | succ n =>
      have h := Stacks.Depth.ModNonzerodivisor.length_le_depth_of_isWeaklyRegular (origin (n+1))
        (rs := List.ofFn MvPolynomial.X) (fun _ h => Ideal.subset_span (List.mem_ofFn.mp h))
        (MvPolynomial.isWeaklyRegular_ofFn_X (R := ℂ) n)
      simpa using h
  have hseq : RingTheory.Sequence.IsWeaklyRegular (S N) [f] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨fun _ _ h => mul_left_cancel₀ hf h,by simp⟩
  have h := LowTwist.depth_quot (origin N) [f] (by simpa) hseq
  rw [Ideal.ofList_singleton,smul_eq_mul,Ideal.mul_top,
    Module.depth_eq_depth_map_algebraMap
      (B := R f) Ideal.Quotient.mk_surjective _ (R f),List.length_singleton,Nat.cast_one] at h
  apply (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
  exact (show 5 ≤ (↑N : ℕ∞) by exact_mod_cast hN).trans (hv.trans h.ge)

def Covers (f : S N) (t : ι → S N) : Prop :=
  point f ≤ (Ideal.span (Set.range fun i => red f (t i))).radical

theorem Covers.base {f : S N} {t : ι → S N} (h : Covers f t) :
    origin N ≤ (Ideal.span (Set.range t) ⊔ rel f).radical := by
  intro p hp
  obtain ⟨n,hn⟩ := h (Ideal.mem_map_of_mem (red f) hp)
  refine ⟨n,?_⟩
  have he : Ideal.span (Set.range t) ⊔ rel f =
      Ideal.comap (red f) (Ideal.span (Set.range fun i => red f (t i))) := by
    rw [show (fun i => red f (t i)) = (red f) ∘ t from rfl,Set.range_comp,
      ← Ideal.map_span,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot,Ideal.mk_ker]
  rw [he,Ideal.mem_comap,map_pow]
  exact hn

theorem Covers.layers {f : S N} {t : ι → S N} (h : Covers f t) (k a : ℕ) :
    Covers (f^k) (fun i => t i ^ a) := by
  rw [Covers,point,Ideal.map_le_iff_le_comap,Ideal.comap_radical]
  apply h.base.trans
  rw [Ideal.radical_le_radical_iff,sup_le_iff,Ideal.span_le,Set.range_subset_iff,
    Ideal.span_singleton_le_iff_mem]
  refine ⟨fun i => ⟨a,?_⟩,k,?_⟩
  · exact Ideal.subset_span (Set.mem_range_self i)
  · rw [Ideal.mem_comap,red_self]
    exact Ideal.zero_mem _

end NcCubic.Paper.Polar.Formal
