/- A rank stratum and the normalized frame chart have the same reduced
closure. Every closed point of the stratum has a frame, and every good
frame admits a pivot normalization which preserves the tensor. -/
module
public import NcCubic.PaperRelativeClosedPoints
public import NcCubic.PaperRelativeIndependent
public import NcCubic.PaperRelativeNormalization
public import NcCubic.PaperRelativeDense

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open PrimeSpectrum JacobiEquations

variable {N k m : ℕ} {σ : Type} (e : Fin N ≃ BlockIndex k m) (hk : 1 ≤ k)

theorem good_mem (hk : 1 ≤ k) (M : Square N (RingOf σ k m)) (x : Input σ k m)
    (hx : Good e M x) : atInput e M x ∈ stratum N k := by
  have hn : (value M x).det ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx.1)
  obtain ⟨b,hb⟩ := exists_frame e hn
  rw [atInput,← hb]
  have hJ := (poisson_volume_iff e b hk (cubic_degree e M x) hx.2).mpr
    ⟨weights x,by rw [hb]; rfl⟩
  exact (point_stratum hk ((volume_iff e b _).mp rfl)
    ((point_total _ (cubic_degree e M x)).mpr ⟨hx.2,hJ⟩) k).mpr rfl

theorem in_chart_locus (x : Input (Slots e) k m) :
    atInput e (chart e) x ∈ zeroLocus (chartIdeal e : Set (Ambient N)) := by
  intro p hp
  exact (atInput_mem e _ x p).mpr (by rw [show pull e (chart e) p = 0 from hp,map_zero])

include hk in
theorem full_vanishes (hN : 0 < N) {p : Ambient N} (hp : p ∈ chartIdeal e) :
    pull e (universalMatrix N k m) p = 0 := by
  rw [vanishes e _ hN (good_full e hk)]
  intro x hx
  have hs := good_mem e hk _ x hx
  have ht := ((point_total _ (cubic_degree _ _ _)).mp hs.1).2
  obtain ⟨z,hz⟩ := chart_range e _ hx.1 (cubic_degree e _ x) hx.2 hk ht
  change atInput e (chart e) z = atInput e (universalMatrix N k m) x at hz
  rw [← hz]
  exact in_chart_locus e z hp

include hk in
theorem stratum_sub (hN : 0 < N) : stratum N k ⊆ zeroLocus (chartIdeal e : Set (Ambient N)) := by
  apply closed_suffices (locallyClosed_stratum hN _) (isClosed_zeroLocus _)
  intro F P hF hx
  obtain ⟨b,hb⟩ := point_normal hF (block_basis_dimension (standard e)) hx
  obtain ⟨hs,hp⟩ := (point_total P hF).mp hx.1
  rw [(volume_iff e b P).mpr hb] at hp ⊢
  obtain ⟨x,hM,hc⟩ := full_range e hF hs hk hp
  intro p h
  rw [← hM,← hc]
  exact (atInput_mem e _ x p).mpr (by rw [full_vanishes e hk hN h,map_zero])

include hk in
theorem stratum_ideal (hN : 0 < N) : vanishingIdeal (stratum N k) = chartIdeal e := by
  apply le_antisymm
  · intro p hp
    change pull e (chart e) p = 0
    rw [vanishes e _ hN (good_chart e hk)]
    exact fun x hx => (mem_vanishingIdeal _ _).mp hp _ (good_mem e hk _ x hx)
  · exact (subset_zeroLocus_iff_le_vanishingIdeal _ _).mp (stratum_sub e hk hN)

include hk in
theorem stratum_closure (hN : 0 < N) :
    closure (stratum N k) = zeroLocus (chartIdeal e : Set (Ambient N)) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure,stratum_ideal e hk hN]

theorem stratum_irreducible (hN : 0 < N) (hk : 1 ≤ k) (hle : 3*k ≤ N) :
    IsIrreducible (stratum N k) := by
  let e : Fin N ≃ BlockIndex k (N-3*k) := Fintype.equivOfCardEq (by
    simp [BlockIndex,Nat.mul_comm]; omega)
  rw [isIrreducible_iff_vanishingIdeal_isPrime,stratum_ideal e hk hN]
  infer_instance

end NcCubic.Paper.Relative
