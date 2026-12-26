/- Diagonal cube roots modulo the common scalar and the natural
permutation action on this quotient. -/
module
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry

abbrev μ₃ := rootsOfUnity 3 ℂ
abbrev Diagonal (N : ℕ) := Fin N → μ₃
abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

def scalars (N : ℕ) : Subgroup (Diagonal N) where
  carrier := {f | ∃ z : μ₃, f = fun _ => z}
  one_mem' := ⟨1,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
    exact ⟨z*w,rfl⟩
  inv_mem' := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z⁻¹,rfl⟩

abbrev ProjectiveDiagonal (N : ℕ) := Diagonal N ⧸ scalars N
variable {N : ℕ}

def move (σ : Perm N) : MulAut (Diagonal N) where
  toFun z i := z (σ.symm i)
  invFun z i := z (σ i)
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp
  map_mul' _ _ := rfl

def moveClass (σ : Perm N) : MulAut (ProjectiveDiagonal N) :=
  QuotientGroup.congr (scalars N) (scalars N) (move σ) (by
    apply le_antisymm
    · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨fun _ => z,⟨z,rfl⟩,rfl⟩)

theorem moveClass_mk (σ : Perm N) (z : Diagonal N) :
    moveClass σ (QuotientGroup.mk z) = QuotientGroup.mk (move σ z) := rfl

def permute (N : ℕ) : Perm N →* MulAut (ProjectiveDiagonal N) where
  toFun := moveClass
  map_one' := by
    apply MulEquiv.ext
    intro z
    induction z using QuotientGroup.induction_on with | _ z =>
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro z
    induction z using QuotientGroup.induction_on with | _ z =>
    rfl

abbrev Monomial (N : ℕ) := SemidirectProduct (ProjectiveDiagonal N) (Perm N) (permute N)

def element (z : Diagonal N) (σ : Perm N) : Monomial N := ⟨QuotientGroup.mk z,σ⟩

theorem element_mul (z w : Diagonal N) (σ τ : Perm N) :
    element z σ * element w τ = element (z * move σ w) (σ*τ) := rfl

theorem element_surjective (p : Monomial N) : ∃ z σ, element z σ = p := by
  rcases p with ⟨c,σ⟩
  induction c using QuotientGroup.induction_on with | _ z =>
  exact ⟨z,σ,rfl⟩

def value (z : μ₃) : ℂ := z.val.val

theorem value_ne (z : μ₃) : value z ≠ 0 := z.val.ne_zero

theorem value_cube (z : μ₃) : value z ^ 3 = 1 := by
  have h := (mem_rootsOfUnity 3 z.val).mp z.property
  exact congrArg Units.val h

end NcCubic.Paper.Fermat.Symmetry
