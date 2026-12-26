/- A genuine block basis for every point of the simultaneous big cell.
The nonpivot coordinate vectors give an explicit complementary basis. -/
module

public import NcCubic.PaperFermatChart
public import NcCubic.PaperFermatCover

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open Module
open JacobiRestriction (parameter)

variable {N : ℕ} (ρ : Partition N)

abbrev count := Fintype.card (Part ρ)
abbrev center := Fintype.card (Free ρ)
abbrev Active := Fin (count ρ) × Fin 3
abbrev Index := BlockIndex (count ρ) (center ρ)

def partLabel : Fin (count ρ) ≃ Part ρ := (Fintype.equivFin (Part ρ)).symm
def centerLabel : Fin (center ρ) ≃ Free ρ := (Fintype.equivFin (Free ρ)).symm

theorem total : N = 3*count ρ + center ρ := by
  unfold center count
  rw [card_free,Nat.add_sub_of_le (parts_le ρ)]

def OpenWeights (w : ChartVar ρ → ℂ) : Prop := ∀ B, w (.inl B) ≠ 0

variable (w : ChartVar ρ → ℂ)

def row : Index ρ → CoordinateSpace N
  | .inl (s,a) => mask ρ (partLabel ρ s) (chartFrame ρ w) a
  | .inr j => Pi.single (centerLabel ρ j).val 1

def position (s : Active ρ) := pivot ρ (partLabel ρ s.1) s.2
def weight (s : Active ρ) := if s.2 = 0 then w (.inl (partLabel ρ s.1)) else 1

theorem row_active (s t : Active ρ) :
    row ρ w (.inl t) (position ρ s) = if t = s then weight ρ w s else 0 := by
  rcases s with ⟨s,a⟩
  rcases t with ⟨t,b⟩
  by_cases h : t = s
  · subst t
    by_cases he : b = a
    · subst b
      simp [row,mask,position,chartFrame,combine,scale,weight]
    · simp [row,mask,position,chartFrame,combine,scale,he]
  · simp [row,mask,position,(partLabel ρ).injective.eq_iff,h,Ne.symm h]

theorem row_central (s : Active ρ) (j : Fin (center ρ)) :
    row ρ w (.inr j) (position ρ s) = 0 := by
  have hn : position ρ s ≠ (centerLabel ρ j).val :=
    fun h => (centerLabel ρ j).property ⟨(partLabel ρ s.1,s.2),h⟩
  simp [row,hn]

theorem row_free (i j : Fin (center ρ)) :
    row ρ w (.inr i) (centerLabel ρ j).val = if i = j then 1 else 0 := by
  have hh : (centerLabel ρ j).val = (centerLabel ρ i).val ↔ i = j := by
    rw [Subtype.val_inj,(centerLabel ρ).injective.eq_iff,eq_comm]
  simp only [row,Pi.single_apply,hh]

theorem weight_ne (hw : OpenWeights ρ w) (s : Active ρ) : weight ρ w s ≠ 0 := by
  unfold weight
  split
  · exact hw _
  · exact one_ne_zero

theorem row_independent (hw : OpenWeights ρ w) : LinearIndependent ℂ (row ρ w) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hv (j : Fin N) :
      (∑ t : Active ρ, c (.inl t) * row ρ w (.inl t) j) +
      (∑ l : Fin (center ρ), c (.inr l) * row ρ w (.inr l) j) = 0 := by
    rw [Fintype.sum_sum_type] at hc
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hc j
  have ha (s : Active ρ) : c (.inl s) = 0 := by
    have h := hv (position ρ s)
    simp [row_active, row_central,mul_ite,weight_ne ρ w hw] at h
    exact h
  rcases i with s | l
  · exact ha s
  · have h := hv (centerLabel ρ l).val
    simpa [ha,row_free,mul_ite] using h

theorem row_card : Fintype.card (Index ρ) = finrank ℂ (CoordinateSpace N) := by
  simpa [Index,BlockIndex,CoordinateSpace,Nat.mul_comm] using (total ρ).symm

def adapted (hw : OpenWeights ρ w) : Basis (Index ρ) ℂ (CoordinateSpace N) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (row_independent ρ w hw) (row_card ρ)

@[simp] theorem adapted_apply (hw : OpenWeights ρ w) (i : Index ρ) :
    adapted ρ w hw i = row ρ w i := by simp [adapted]

theorem adapted_tensor (hw : OpenWeights ρ w) :
    HasBlockTrivector (parameter (chart ρ w)) (adapted ρ w hw) := by
  rw [hasBlockTrivector_iff_exterior,parameter,LinearEquiv.symm_apply_apply,
    chart,frames,Equiv.apply_symm_apply,← Equiv.sum_comp (partLabel ρ)]
  simp only [adapted_apply,row]

end NcCubic.Paper.Fermat
