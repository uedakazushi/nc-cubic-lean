/- Two-element regular sequences and extension of sections.
The cancellation argument is the module version of the one in
StacksFrontier/RingTheory/LocalCohomology/HartshorneConnectedness.lean
(Apache-2.0), Stacks Tag 0BLR. -/
module

public import StacksFrontier.RingTheory.Depth.Criteria
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section
namespace NcCubic.Paper.ResidualZero.Hartogs
open RingTheory.Sequence
open scoped Pointwise

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {I : Ideal R} {x y : R}

theorem regular_pair [Module.Finite R M] (h : (2 : ℕ∞) ≤ Module.depth R I M) :
    ∃ x ∈ I, ∃ y ∈ I, IsSMulRegular M x ∧ IsSMulRegular (QuotSMulTop x M) y := by
  by_contra hn
  have hd : Module.depth R I M ≤ 1 := by
    apply Stacks.Depth.ModNonzerodivisor.depth_le_of_forall_isWeaklyRegular_length_le
    rintro (_|⟨x,_|⟨y,t⟩⟩) hm hr
    · simp
    · simp
    · obtain ⟨hx,hy⟩ := (isWeaklyRegular_cons_iff M x _).mp hr
      exact (hn ⟨x,hm x (by simp),y,hm y (by simp),hx,
        ((isWeaklyRegular_cons_iff _ y _).mp hy).1⟩).elim
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (h.trans hd)

theorem divide (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (n : ℕ) {a b : M} (h : y • a = x ^ n • b) : ∃ u, x ^ n • u = a := by
  induction n generalizing a with
  | zero => exact ⟨a,by simp⟩
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    have hm : y • a ∈ x • (⊤ : Submodule R M) :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x^n • b,Submodule.mem_top,h.symm⟩
    have he : (Submodule.Quotient.mk a : QuotSMulTop x M) = 0 := by
      apply hy
      change y • (Submodule.Quotient.mk a : QuotSMulTop x M) = y • (0 : QuotSMulTop x M)
      rw [smul_zero,← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hm
    obtain ⟨a,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ((Submodule.Quotient.mk_eq_zero _).mp he)
    rw [smul_comm] at h
    obtain ⟨u,hu⟩ := ih (hx h)
    exact ⟨u,by rw [pow_succ',mul_smul,hu]⟩

/-- A depth-two submodule of a module without I-torsion is saturated
for the action of I. No freeness or domain hypothesis is required. -/
theorem saturated [Module.Finite R M] {N : Type} [AddCommGroup N] [Module R N]
    (h : (2 : ℕ∞) ≤ Module.depth R I M) (f : M →ₗ[R] N) (hf : Function.Injective f)
    (hn : ∀ v : N, (∀ r ∈ I, ∃ n : ℕ, r^n • v = 0) → v = 0)
    (v : N) (hv : ∀ r ∈ I, ∃ n : ℕ, r^n • v ∈ f.range) : v ∈ f.range := by
  obtain ⟨x,hx,y,hy,hr,hs⟩ := regular_pair h
  obtain ⟨m,a,ha⟩ := hv x hx
  obtain ⟨n,b,hb⟩ := hv y hy
  have he : y^n • a = x^m • b := by
    apply hf
    rw [map_smul,map_smul,ha,hb,smul_comm]
  obtain ⟨u,rfl⟩ := divide hr (hs.pow n) m he
  refine ⟨u,sub_eq_zero.mp (hn _ ?_)⟩
  intro r hr'
  obtain ⟨l,c,hc⟩ := hv r hr'
  refine ⟨l,?_⟩
  rw [smul_sub,← hc,← map_smul]
  apply sub_eq_zero.mpr
  apply congrArg f
  apply hr.pow m
  apply hf
  simp only [map_smul] at ha ⊢
  rw [hc,smul_comm,ha,smul_comm]

end NcCubic.Paper.ResidualZero.Hartogs
