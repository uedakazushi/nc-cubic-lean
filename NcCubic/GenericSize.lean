/- A two-block incidence bound.  The complement has dimension m.
We keep six normalized vectors as parameters. -/
module
public import NcCubic.GenericTwo
public import NcCubic.FermatDimensions
public import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open MvPolynomial Module FermatDimensions BlockRank

abbrev Cubics (σ : Type) := ↥(homogeneousSubmodule σ ℂ 3)

theorem cubic_finrank (σ : Type) [Fintype σ] :
    finrank ℂ (Cubics σ) = cubics (Fintype.card σ) := by
  unfold Cubics
  rw [finrank_homogeneousSubmodule]
  generalize Fintype.card σ = n
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+2) 3
  have he := six_cubics n
  norm_num [Nat.descFactorial, Nat.factorial] at h
  rw [show n+3-1 = n+2 by omega]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [he,← h]
  ring

variable (m : ℕ)
abbrev Small (m : ℕ) := Cubics (Fin 3 ⊕ Fin m)
abbrev Center (m : ℕ) := Cubics (Fin m)

def addBlocks : Small m × Small m →ₗ[ℂ] Poly 2 m where
  toFun p := rename (blockVariable (0 : Fin 2)) p.1.val +
    rename (blockVariable (1 : Fin 2)) p.2.val
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
    abel
  map_smul' t p := by simp [smul_add]

abbrev Allowed := (addBlocks m).range

/-- Moving a pure central cubic between the two summands is redundant. -/
def pushCenter : Center m →ₗ[ℂ] Small m where
  toFun g := ⟨rename Sum.inr g.val,
    (show g.val.IsHomogeneous 3 from g.property).rename_isHomogeneous⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem kernel_size : cubics m ≤ finrank ℂ (addBlocks m).ker := by
  let T : Center m →ₗ[ℂ] Small m × Small m := (pushCenter m).prod (-(pushCenter m))
  have ht (x : Center m) : T x ∈ (addBlocks m).ker := by
    rw [LinearMap.mem_ker]
    change rename (blockVariable (0 : Fin 2)) (rename Sum.inr x.val) +
      rename (blockVariable (1 : Fin 2)) (-(rename Sum.inr x.val)) = 0
    rw [map_neg,rename_rename,rename_rename]
    exact add_neg_cancel _
  let L := T.codRestrict _ ht
  have h : Function.Injective L := by
    intro x y he
    exact Subtype.ext (rename_injective (R := ℂ) (Sum.inr : Fin m → Fin 3 ⊕ Fin m)
      Sum.inr_injective (congrArg (fun z : (addBlocks m).ker => z.val.1.val) he))
  simpa only [Center,cubic_finrank,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective h

theorem allowed_size :
    finrank ℂ (Allowed m) + cubics m ≤ 2 * cubics (m+3) := by
  have he := (addBlocks m).finrank_range_add_finrank_ker
  refine (Nat.add_le_add_left (kernel_size m) _).trans ?_
  rw [he,Module.finrank_prod]
  simp [Small,cubic_finrank, Nat.add_comm, two_mul]

theorem incidence_size :
    6 * (m+5) + finrank ℂ (Allowed m) < cubics (m+6) := by
  have hr := allowed_size m
  have he : 6*cubics (m+6) + 6*cubics m =
      12 * cubics (m+3) + 54*m + 216 := by
    rw [show 12 * cubics (m+3) = 2 * (6 * cubics (m+3)) by ring,
      six_cubics,six_cubics,six_cubics]
    ring
  omega

end NcCubic.Paper.Generic
