/- Every possible relative rank occurs over the Fermat cubic.
For rank 2k use k-1 parts of size three and one remaining part. -/
module
public import NcCubic.PaperFermatUnequal
public import NcCubic.PaperRelativeComponents

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
variable {N : ℕ}

def lengthIndex (h : 0 < N) (p : Shapes N) : Relative.Index N :=
  ⟨p.val.parts.card - 1,by
    obtain ⟨ρ,rfl⟩ := shape_surjective N p
    change (sizes ρ).card - 1 < N/3
    rw [size_count]
    have hp : 1 ≤ count ρ := parts_pos ρ h
    have hl : 3 * count ρ ≤ N := parts_le ρ
    omega⟩

theorem length_count (h : 0 < N) (p : Shapes N) :
    Relative.count (lengthIndex h p) = p.val.parts.card := by
  obtain ⟨ρ,rfl⟩ := shape_surjective N p
  change (sizes ρ).card - 1 + 1 = (sizes ρ).card
  rw [size_count,Nat.sub_add_cancel (parts_pos ρ h)]

theorem length_surjective (h : 0 < N) : Function.Surjective (lengthIndex h) := by
  intro i
  have hi := Relative.count_le i
  unfold Relative.count at hi
  let m := (N - 3*i.val) ::ₘ Multiset.replicate i.val 3
  have hl : ∀ x ∈ m, 3 ≤ x := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · have e : x = 3 := (Multiset.mem_replicate.mp hx).2
      exact e.ge
  have hs : m.sum = N := by
    rw [show m = _ ::ₘ _ from rfl,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul]
    omega
  let p : Shapes N := ⟨⟨m,fun {x} hx => Nat.lt_of_lt_of_le (by decide : 0 < 3) (hl x hx),
    hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  refine ⟨p,Fin.ext ?_⟩
  change m.card - 1 = i.val
  simp [m]

end NcCubic.Paper.Fermat
