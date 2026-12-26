/- Low-degree Koszul exactness with repeated indices allowed.
The radical of the chosen coordinate ideal need only contain the
ideal at which the depth bound is known. -/
module
public import StacksFrontier.RingTheory.Depth.Criteria
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Koszul
open scoped Pointwise
variable {R ι M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {s : ι → R} {J : Ideal R}

theorem div {a : R} {y : M} (h : (Submodule.Quotient.mk y : QuotSMulTop a M) = 0) :
    ∃ x : M, a • x = y := by
  obtain ⟨x,_,he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp h)
  exact ⟨x,he⟩

variable [IsNoetherianRing R] [Module.Finite R M]
variable (hs : J ≤ (Ideal.span (Set.range s)).radical)
include hs

omit [IsNoetherianRing R] in
theorem regular (hd : 1 ≤ Module.depth R J M) :
    ∃ x ∈ Ideal.span (Set.range s), x ∈ J ∧ IsSMulRegular M x := by
  obtain ⟨a,ha,hr⟩ :=
    Stacks.Depth.ModNonzerodivisor.exists_mem_isSMulRegular_of_depth_ne_zero
      J (ne_of_gt (lt_of_lt_of_le zero_lt_one hd))
  obtain ⟨n,hn⟩ := hs ha
  exact ⟨a^(n+1),by rw [pow_succ']; exact Ideal.mul_mem_left _ _ hn,
    J.pow_mem_of_mem ha _ (Nat.succ_pos _),hr.pow _⟩

theorem step {d : ℕ∞} (hd : d + 1 ≤ Module.depth R J M) :
    ∃ x ∈ Ideal.span (Set.range s), IsSMulRegular M x ∧
      d ≤ Module.depth R J (QuotSMulTop x M) := by
  obtain ⟨x,hx,hj,hr⟩ := regular hs ((le_add_self).trans hd)
  refine ⟨x,hx,hr,(ENat.add_le_add_iff_right (k := 1) (by simp)).mp ?_⟩
  rw [(Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append J M).1 x hj hr]
  exact hd

omit [IsNoetherianRing R] in
theorem cancel (hd : 1 ≤ Module.depth R J M) {w : M} (hw : ∀ i, s i • w = 0) : w = 0 := by
  obtain ⟨x,hx,hj,hr⟩ := regular hs hd
  apply hr
  change x • w = x • (0 : M)
  rw [smul_zero]
  clear hr hj
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact hw i
  | zero => exact zero_smul _ _
  | add _ _ _ _ ha hb => rw [add_smul,ha,hb,add_zero]
  | smul a _ _ h => rw [smul_eq_mul,mul_smul,h,smul_zero]

theorem zero (hd : 2 ≤ Module.depth R J M) (w : ι → M)
    (hw : ∀ i j, s i • w j = s j • w i) :
    ∃ v : M, ∀ i, w i = s i • v := by
  obtain ⟨x,hx,hr,hd'⟩ := step hs (d := 1) (by rwa [one_add_one_eq_two])
  have h : ∃ u : M, ∀ i, x • w i = s i • u := by
    clear hr hd'
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact ⟨w i,hw i⟩
    | zero => exact ⟨0,fun _ => by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,h⟩ := ha
      obtain ⟨b,k⟩ := hb
      exact ⟨a+b,fun _ => by rw [add_smul,h,k,smul_add]⟩
    | smul c _ _ h =>
      obtain ⟨a,h⟩ := h
      exact ⟨c • a,fun _ => by rw [smul_eq_mul,mul_smul,h,smul_comm]⟩
  obtain ⟨u,hu⟩ := h
  have hv : (Submodule.Quotient.mk u : QuotSMulTop x M) = 0 := by
    apply cancel hs hd'
    intro i
    rw [← Submodule.Quotient.mk_smul,← hu]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w i,Submodule.mem_top,rfl⟩)
  obtain ⟨v,rfl⟩ := div hv
  exact ⟨v,fun i => hr (by dsimp only; rw [hu,smul_comm])⟩

theorem one (hd : 3 ≤ Module.depth R J M) (w : ι → ι → M)
    (hw : ∀ i j k, s i • w j k = s j • w i k - s k • w i j) :
    ∃ v : ι → M, ∀ i j, w i j = s i • v j - s j • v i := by
  obtain ⟨x,hx,hr,hd'⟩ := step hs (d := 2) (show 3 ≤ _ from hd)
  have h : ∃ u : ι → M, ∀ i j, x • w i j = s i • u j - s j • u i := by
    clear hr hd'
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact ⟨w i,hw i⟩
    | zero => exact ⟨0,fun _ _ => by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,h⟩ := ha
      obtain ⟨b,k⟩ := hb
      exact ⟨a+b,fun _ _ => by simp only [add_smul,h,k,Pi.add_apply,smul_add]; abel⟩
    | smul c _ _ h =>
      obtain ⟨a,h⟩ := h
      exact ⟨c • a,fun _ _ => by simp only [smul_eq_mul,mul_smul,h,Pi.smul_apply,smul_sub,
        smul_comm c]⟩
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,hb⟩ := zero hs hd' (fun i => Submodule.Quotient.mk (u i)) (by
    intro i j
    apply sub_eq_zero.mp
    rw [← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_sub,
      ← hu]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w i j,Submodule.mem_top,rfl⟩))
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ b
  choose v hv using fun i => div (a := x) (y := u i - s i • b) (by
    rw [Submodule.Quotient.mk_sub,Submodule.Quotient.mk_smul,hb,sub_self])
  refine ⟨v,fun i j => hr ?_⟩
  dsimp only
  rw [hu,smul_sub,smul_comm x,smul_comm x,hv,hv,smul_sub,smul_sub,smul_comm (s i) (s j)]
  abel

theorem two (hd : 4 ≤ Module.depth R J M) (w : ι → ι → ι → M)
    (hw : ∀ i j k l, s i • w j k l = s j • w i k l - s k • w i j l + s l • w i j k) :
    ∃ v : ι → ι → M, ∀ i j k, w i j k = s i • v j k - s j • v i k + s k • v i j := by
  obtain ⟨x,hx,hr,hd'⟩ := step hs (d := 3) (show 4 ≤ _ from hd)
  have h : ∃ u : ι → ι → M, ∀ i j k,
      x • w i j k = s i • u j k - s j • u i k + s k • u i j := by
    clear hr hd'
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact ⟨w i,hw i⟩
    | zero => exact ⟨0,fun _ _ _ => by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,h⟩ := ha
      obtain ⟨b,k⟩ := hb
      exact ⟨a+b,fun _ _ _ => by simp only [add_smul,h,k,Pi.add_apply,smul_add]; abel⟩
    | smul c _ _ h =>
      obtain ⟨a,h⟩ := h
      exact ⟨c • a,fun _ _ _ => by simp only [smul_eq_mul,mul_smul,h,Pi.smul_apply,smul_sub,
        smul_add,smul_comm c]⟩
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,hb⟩ := one hs hd' (fun i j => Submodule.Quotient.mk (u i j)) (by
    intro i j k
    apply sub_eq_zero.mp
    rw [sub_sub_eq_add_sub,add_sub_right_comm,
      ← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_sub,← Submodule.Quotient.mk_add,← hu]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w i j k,Submodule.mem_top,rfl⟩))
  choose a ha using fun i => Submodule.Quotient.mk_surjective _ (b i)
  choose v hv using fun i j => div (a := x) (y := u i j - (s i • a j - s j • a i)) (by
    simp only [Submodule.Quotient.mk_sub,Submodule.Quotient.mk_smul,hb,ha,sub_self])
  refine ⟨v,fun i j k => hr ?_⟩
  dsimp only
  rw [hu,smul_add,smul_sub,smul_comm x,smul_comm x,smul_comm x,hv,hv,hv]
  simp only [smul_sub,smul_comm (s i) (s j),smul_comm (s i) (s k),smul_comm (s j) (s k)]
  abel

end NcCubic.Paper.Polar.Koszul
