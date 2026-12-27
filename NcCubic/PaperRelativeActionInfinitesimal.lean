/- Infinitesimal freeness of the weighted action on smooth cubics,
over every complex algebra. -/
module
public import NcCubic.PaperRelativeActionBase
public import NcCubic.PaperRelativeGroupChartPoints
public import NcCubic.PaperFixedUnramified
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeAction
open Family RelativeGroup ProjectiveAut
variable {N : ℕ} [NeZero N] {A B : Type} [CommRing A] [CommRing B]
  [Algebra ℂ A] [Algebra ℂ B]

omit [Algebra ℂ A] [Algebra ℂ B] in
theorem unit_of_square_zero (f : A →+* B) (hf : SquareZero f) {a : A} (h : f a = 1) :
    IsUnit a := by
  have h₀ : f (a-1) = 0 := by rw [map_sub,h,map_one,sub_self]
  have he : a*(2-a) = 1 := by linear_combination -hf _ _ h₀ h₀
  exact ⟨⟨_,_,he,(mul_comm _ _).trans he⟩,rfl⟩

theorem infinitesimal_one (f : A →ₐ[ℂ] B) (hf : SquareZero f.toRingHom)
    (F : Cubic N A) (hF : SmoothGradient F.val) (x : Point N A)
    (hx : Point.base f x = 1) (he : x • F = F) : x = 1 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let i : Fin N := ⟨0,hN⟩
  have h : f.toRingHom (mixed x.val (i,i) (i,i)) = 1 := by
    change mixed (Point.base f x).val (i,i) (i,i) = 1
    rw [hx]
    change mixed (raw (1 : Change N B)) (i,i) (i,i) = 1
    simp [mixed_raw,entry,direct]
  obtain ⟨g,hg,hg'⟩ := x.property.lift (unit_of_square_zero _ hf h)
  have h₁ : Point.change g = x := Subtype.ext hg
  rw [← h₁,Point.base_change] at hx
  rw [← h₁] at he
  have hk : Change.base f.toRingHom g = 1 :=
    normalized_unique (i,i) ((congrArg f hg').trans (map_one _))
      (by simp [entry,direct]) (congrArg Subtype.val hx)
  let E : Equation N A := ⟨F.val,F.property,hF⟩
  have hs : g ∈ stabilizer E := (Cubic.change g F).symm.trans (congrArg Subtype.val he)
  let y : Normalized E (coordinate i i) := ⟨g,hs,(measure_coordinate _ _ _).trans hg'⟩
  let z : Normalized E (coordinate i i) := ⟨1,(stabilizer E).one_mem,by
    rw [measure_coordinate]; simp⟩
  have hy : y = z := unique_lift E hN _ _ hf y z (hk.trans (map_one _).symm)
  rw [← h₁,show g = 1 from congrArg Subtype.val hy]
  rfl

theorem infinitesimal_unique (f : A →ₐ[ℂ] B) (hf : SquareZero f.toRingHom)
    (F : Cubic N A) (hF : SmoothGradient F.val) (x y : Point N A)
    (hx : Point.base f x = Point.base f y) (he : x • F = y • F) : x = y := by
  apply (inv_mul_eq_one).mp
  exact infinitesimal_one f hf F hF _ (by rw [Point.base_mul,Point.base_inv,hx,inv_mul_cancel])
    (by rw [mul_smul,← he,inv_smul_smul])

end NcCubic.Paper.RelativeAction
