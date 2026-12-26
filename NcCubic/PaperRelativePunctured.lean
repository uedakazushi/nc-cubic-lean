/- Zero and nonzero loci in the smooth incidence scheme. -/
module
public import NcCubic.PaperRelativeComponents
public import NcCubic.PaperFermatOpen
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open JacobiEquations HessianCompatibility
variable {N : ℕ} {F : CubicPolynomial N} {P : Exterior N ℂ}

def zeroLocus (N : ℕ) : Set (Space N) :=
  PrimeSpectrum.zeroLocus (Set.range (MvPolynomial.X : Variables N → Ambient N))

theorem point_zero_iff : point F P ∈ zeroLocus N ↔ P = 0 := by
  constructor
  · intro h
    apply (basis N ℂ).equivFun.injective
    funext s
    rw [map_zero,Pi.zero_apply,← evaluate_X F]
    exact h (Set.mem_range_self s)
  · rintro rfl _ ⟨s,rfl⟩
    change evaluate F 0 (MvPolynomial.X s) = 0
    rw [evaluate_X,map_zero,Pi.zero_apply]

theorem rank_zero_iff : point F P ∈ rankLE N 0 ↔ P = 0 := by
  refine ⟨?_,by rintro rfl; exact zero_rank _⟩
  intro h
  apply (exteriorTrivectorEquiv N).injective
  rw [map_zero]
  apply AlternatingMap.ext
  intro α
  have hα : ![α 0, α 1, α 2] = α := by funext i; fin_cases i <;> rfl
  have he := point_rankLE.mp h (fun _ => α 0) (fun _ => α 1) (fun _ => α 2)
  rw [Matrix.det_fin_one,Matrix.of_apply,contraction_eval,hα] at he
  exact he

theorem rank_zero (N : ℕ) : rankLE N 0 = zeroLocus N := by
  have hz : IsClosed (zeroLocus N) := PrimeSpectrum.isClosed_zeroLocus _
  apply Set.Subset.antisymm
  · apply closed_suffices (rank_closed _ _).isLocallyClosed hz
    intro F P _
    rw [point_zero_iff,rank_zero_iff]
    exact id
  · apply closed_suffices hz.isLocallyClosed (rank_closed _ _)
    intro F P _
    rw [point_zero_iff,rank_zero_iff]
    exact id

def nonzero (N : ℕ) : Set (total N) := (Subtype.val ⁻¹' zeroLocus N)ᶜ

theorem nonzero_open (N : ℕ) : IsOpen (nonzero N) :=
  ((PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val).isOpen_compl

theorem piece_nonzero (i : Index N) : piece i ⊆ nonzero N := by
  have hs : stratum N (count i) ⊆ (zeroLocus N)ᶜ := by
    intro x hx hz
    have h : zeroLocus N ⊆ rankLE N (3*count i - 1) := by
      apply closed_suffices (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed (rank_closed _ _)
      intro F P _ hp
      rw [point_zero_iff.mp hp]
      exact zero_rank _
    exact hx.2.2 (h hz)
  exact fun _ hx => hs hx

theorem meets_nonzero (hN : 3 ≤ N) (Z : Set (total N))
    (hz : Z ∈ irreducibleComponents (total N)) : (Z ∩ nonzero N).Nonempty := by
  obtain ⟨i,hi⟩ := (components hN).surjective ⟨Z,hz⟩
  have he : component i = Z := congrArg Subtype.val hi
  obtain ⟨x,hx⟩ := (piece_irreducible i).nonempty
  exact ⟨x,he ▸ subset_closure hx,piece_nonzero i hx⟩

def puncturedComponents (hN : 3 ≤ N) : Index N ≃ irreducibleComponents (nonzero N) :=
  (components hN).trans (Fermat.openComponents (nonzero_open N) (meets_nonzero hN))

end NcCubic.Paper.Relative
