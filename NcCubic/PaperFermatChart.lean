/- Simultaneous big cells of the Grassmann cones. Along with each
nonzero pivot minor there are three coordinates for each nonpivot
column, so the same variables describe all cells at once. -/
module

public import NcCubic.PaperFermatProduct
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial

variable {N : ℕ} (ρ : Partition N)

def pivotPos (x : Part ρ × Fin 3) : Fin N := pivot ρ x.1 x.2

theorem pivotPos_injective : Function.Injective (pivotPos ρ) := by
  rintro ⟨B,i⟩ ⟨C,j⟩ h
  have he : B = C := by simpa [pivotPos] using congrArg (owner ρ) h
  subst C
  exact Prod.ext rfl ((pivot ρ B).injective h)

abbrev Free := {i : Fin N // i ∉ Set.range (pivotPos ρ)}
abbrev ChartVar := Part ρ ⊕ (Fin 3 × Free ρ)
abbrev ChartAlgebra := MvPolynomial (ChartVar ρ) ℂ

theorem card_free : Fintype.card (Free ρ) = N - 3 * Fintype.card (Part ρ) := by
  unfold Free
  rw [Fintype.card_subtype_compl (fun i => i ∈ Set.range (pivotPos ρ)),
    Set.card_range_of_injective (pivotPos_injective ρ),Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Nat.mul_comm]

theorem card_chart : Fintype.card (ChartVar ρ) = 3*N - 8*Fintype.card (Part ρ) := by
  unfold ChartVar
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_free]
  have := parts_le ρ
  omega

variable {R : Type*} [CommRing R]

/-- The three selected columns in every part are the identity. -/
def echelon (w : ChartVar ρ → R) : Frame N R := fun a j =>
  if h : j ∈ Set.range (pivotPos ρ) then
    if pivot ρ (owner ρ j) a = j then 1 else 0
  else w (.inr (a,⟨j,h⟩))

@[simp] theorem echelon_pivot (w : ChartVar ρ → R) (B : Part ρ) (a b : Fin 3) :
    echelon ρ w a (pivot ρ B b) = if a = b then 1 else 0 := by
  have h : pivot ρ B b ∈ Set.range (pivotPos ρ) := ⟨(B,b),rfl⟩
  simp [echelon, h, (pivot ρ B).injective.eq_iff]

theorem echelon_free (w : ChartVar ρ → R) (a : Fin 3) (j : Free ρ) :
    echelon ρ w a j.val = w (.inr (a,j)) := by simp [echelon,j.property]

theorem echelon_minor (w : ChartVar ρ → R) (B : Part ρ) :
    plucker (echelon ρ w) (pivot ρ B) = 1 := by
  have h : Matrix.of (fun a b => echelon ρ w a (pivot ρ B b)) = 1 := by
    ext a b
    simp [Matrix.one_apply]
  rw [plucker,h,Matrix.det_one]

theorem echelon_update (w : ChartVar ρ → R) (B : Part ρ) (a : Fin 3) (j : Free ρ) :
    plucker (echelon ρ w) (Function.update (pivot ρ B) a j.val) = w (.inr (a,j)) := by
  have he : Matrix.of (fun b c => echelon ρ w b (Function.update (pivot ρ B) a j.val c)) =
      Matrix.updateCol 1 a (fun b => w (.inr (b,j))) := by
    ext b c
    by_cases h : c = a
    · subst c
      simp [echelon_free]
    · simp [h, Matrix.one_apply]
  rw [plucker,he,← Matrix.cramer_apply,Matrix.cramer_one]
  rfl

def chartFrame (w : ChartVar ρ → R) : Frame N R :=
  combine ρ (fun B => scale (w (.inl B)) (echelon ρ w))

variable [Algebra ℂ R]

def chart (w : ChartVar ρ → R) : Param N →ₐ[ℂ] R := frames ρ (chartFrame ρ w)

theorem chart_in (w : ChartVar ρ → R) {B : Part ρ} {i : Triple N} (hi : Inside ρ B i) :
    chart ρ w (u i) = w (.inl B) * plucker (echelon ρ w) i := by
  rw [chart,frames_in ρ _ hi,chartFrame, combine_plucker ρ _ hi, plucker_scale]

theorem chart_pivot (w : ChartVar ρ → R) (B : Part ρ) :
    chart ρ w (u (pivot ρ B)) = w (.inl B) := by
  rw [chart_in ρ _ (inside_pivot ρ B),echelon_minor,mul_one]

def freeMinor (a : Fin 3) (j : Free ρ) : Triple N :=
  Function.update (pivot ρ (owner ρ j.val)) a j.val

theorem chart_free (w : ChartVar ρ → R) (a : Fin 3) (j : Free ρ) :
    chart ρ w (u (freeMinor ρ a j)) = w (.inl (owner ρ j.val)) * w (.inr (a,j)) := by
  rw [freeMinor,chart_in ρ _ (Inside.update ρ (inside_pivot ρ _) _ rfl), echelon_update]

def chartMap : Param N →ₐ[ℂ] ChartAlgebra ρ := chart ρ X

theorem chart_specialize (w : ChartVar ρ → R) :
    (aeval w).comp (chartMap ρ) = chart ρ w := by
  rw [chartMap,chart,chart,frames_map]
  congr 1
  funext a j
  simp only [chartFrame,combine,scale,echelon]
  split_ifs <;> simp

end NcCubic.Paper.Fermat
