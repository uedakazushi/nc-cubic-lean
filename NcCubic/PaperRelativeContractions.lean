/- Closed rank conditions for the support map.  Testing against all
linear forms avoids a preferred choice of basis in the domain. -/
module
public import NcCubic.PaperRelativeVolume
public import NcCubic.PaperNonellipticIntrinsic

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial JacobiEquations HessianCompatibility SupportConstruction Module
variable {N d k m : ℕ} {F : CubicPolynomial N} {P : Exterior N ℂ}

def test (α β γ : Covector N) : Ambient N :=
  ∑ s : Variables N, algebraMap ℂ (Ambient N)
    (γ (contraction (exteriorTrivectorEquiv N (basis N ℂ s)) α β)) * X s

theorem evaluate_test (α β γ : Covector N) :
    evaluate F P (test α β γ) = γ (contraction (exteriorTrivectorEquiv N P) α β) := by
  simp only [test,map_sum,map_mul,AlgHom.commutes,evaluate_X,
    contraction_eval]
  conv_rhs => rw [← (basis N ℂ).sum_repr P]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def minors (a b c : Fin (d+1) → Covector N) : Ambient N :=
  (Matrix.of fun i j => test (a j) (b j) (c i)).det

def rankLE (N d : ℕ) : Set (Space N) :=
  PrimeSpectrum.zeroLocus {p | ∃ a b c : Fin (d+1) → Covector N, p = minors a b c}

theorem rank_closed (N d : ℕ) : IsClosed (rankLE N d) := PrimeSpectrum.isClosed_zeroLocus _

theorem point_rankLE :
    point F P ∈ rankLE N d ↔
      ∀ a b c : Fin (d+1) → Covector N,
        (Matrix.of fun i j => c i (contraction (exteriorTrivectorEquiv N P) (a j) (b j))).det = 0 := by
  have he (a b c : Fin (d+1) → Covector N) :
      evaluate F P (minors a b c) =
        (Matrix.of fun i j => c i (contraction (exteriorTrivectorEquiv N P) (a j) (b j))).det := by
    rw [minors,← AlgHom.coe_toRingHom,RingHom.map_det]
    apply congrArg Matrix.det
    exact Matrix.ext fun _ _ => evaluate_test _ _ _
  constructor
  · intro h a b c
    rw [← he]
    exact h (show minors a b c ∈ _ from ⟨a,b,c,rfl⟩)
  · rintro h _ ⟨a,b,c,rfl⟩
    exact (he a b c).trans (h a b c)

theorem rank_upper
    (h : finrank ℂ (support (exteriorTrivectorEquiv N P)) ≤ d) : point F P ∈ rankLE N d := by
  rw [point_rankLE]
  intro a b c
  let S := support (exteriorTrivectorEquiv N P)
  let v (i : Fin (d+1)) : S := ⟨contraction (exteriorTrivectorEquiv N P) (a i) (b i),
    Submodule.subset_span ⟨(a i,b i),rfl⟩⟩
  let L := (LinearMap.pi c).comp S.subtype
  by_contra hn
  have hl : LinearIndependent ℂ (L ∘ v) := Matrix.linearIndependent_cols_of_det_ne_zero hn
  have hv := (LinearIndependent.of_comp L hl).fintype_card_le_finrank
  rw [Fintype.card_fin] at hv
  exact Nat.not_succ_le_self d (hv.trans h)

theorem rank_block_iff {b : Frame N k m}
    (hb : HasBlockTrivector (exteriorTrivectorEquiv N P) b) :
    point F P ∈ rankLE N d ↔ 3*k ≤ d := by
  refine ⟨?_,fun h => rank_upper (by rw [Nonelliptic.support_rank hb,Nat.mul_comm]; exact h)⟩
  intro h
  by_contra hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+1)) ≤ Fintype.card (Fin k × Fin 3) by simp; omega)
  let a (i : Fin (d+1)) := b.dualBasis (.inl ((f i).1,BlockHessian.firstIndex (f i).2))
  let c (i : Fin (d+1)) := b.dualBasis (.inl ((f i).1,BlockHessian.secondIndex (f i).2))
  let z (i : Fin (d+1)) := b.dualBasis (.inl (f i))
  have hm : Matrix.of (fun i j => z i
      (contraction (exteriorTrivectorEquiv N P) (a j) (c j))) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    dsimp only [a,c,z]
    rw [BlockHessian.contraction_dual_cyclic _ b hb,Prod.mk.eta,Basis.dualBasis_apply_self]
    simp [eq_comm]
  have hz := point_rankLE.mp h a c z
  rw [hm,Matrix.det_one] at hz
  exact one_ne_zero hz

def stratum (N k : ℕ) : Set (Space N) :=
  total N ∩ (rankLE N (3*k) \ rankLE N (3*k-1))

theorem point_stratum {b : Frame N k m} (hk : 1 ≤ k)
    (hb : HasBlockTrivector (exteriorTrivectorEquiv N P) b) (ht : point F P ∈ total N)
    (l : ℕ) : point F P ∈ stratum N l ↔ k = l := by
  change (point F P ∈ total N ∧ point F P ∈ rankLE N (3*l) ∧ point F P ∉ rankLE N (3*l-1)) ↔ _
  rw [rank_block_iff hb,rank_block_iff hb,and_iff_right ht]
  omega

end NcCubic.Paper.Relative
