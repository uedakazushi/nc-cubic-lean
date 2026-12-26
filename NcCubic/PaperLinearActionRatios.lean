/- The projective point associated to a morphism into the jth chart is
obtained by evaluating the functions Tᵢ/Tⱼ. -/
module
public import NcCubic.PaperLinearActionChart
public import NcCubic.PaperLinearActionInterface
public import NcCubic.PaperThickeningChart

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Family
open Stacks.AlgebraicGeometry.ProjPolyChart
open DegreeOneChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

section
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1)

theorem chartEval_dehom (r : A →+* ℂ) (hr : r f = 1) (w : Away 𝒜 f →+* ℂ)
    (he : w.comp (dehom 𝒜 hf) = r) : chartEval 𝒜 r (show r f ≠ 0 by rw [hr]; exact one_ne_zero) = w := by
  apply RingHom.ext
  intro u
  obtain ⟨d,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hf u
  have h := chartEval_mk 𝒜 r (show r f ≠ 0 by rw [hr]; exact one_ne_zero) hf d a ha
  rw [show r f ^ d = 1 by rw [hr,one_pow],one_mul] at h
  have hd := dehom_of_mem 𝒜 hf (n := d) (a := a) (by simpa using ha)
  exact h.symm.trans ((DFunLike.congr_fun he.symm a).trans (congrArg w hd))

theorem dehom_zero (c : 𝒜 0) :
    dehom 𝒜 hf c = fromZeroRingHom 𝒜 _ c := by
  rw [dehom_of_mem 𝒜 hf c.property]
  apply val_injective
  change Localization.mk c.val ⟨f^0,_⟩ = Localization.mk c.val 1
  congr 1
  exact Subtype.ext (pow_zero _)

end

variable {n : ℕ} (j : Fin (n+1))

abbrev ChartRing := Away (polyGrading ℂ n) (X j)

abbrev ratio (i : Fin (n+1)) : ChartRing j :=
  dehom (polyGrading ℂ n) (X_mem_one ℂ n j) (X i)

abbrev chartι := Proj.awayι (polyGrading ℂ n) (X j) (X_mem_one ℂ n j) Nat.one_pos

theorem ratio_self : ratio j j = 1 := dehom_self _ _

theorem ambient_of_ratios (w : ChartRing j →+* ℂ)
    (hc : ∀ c : ℂ, w (dehom (polyGrading ℂ n) (X_mem_one ℂ n j) (C c)) = c) :
    ∃ hx : (fun i => w (ratio j i)) ≠ 0,
      chartι j (prime w) = ambientPoint (fun i => w (ratio j i)) hx := by
  let x : Fin (n+1) → ℂ := fun i => w (ratio j i)
  have hx : x j = 1 := by dsimp [x]; rw [ratio_self,map_one]
  have h0 : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h j))
  have he : w.comp (dehom (polyGrading ℂ n) (X_mem_one ℂ n j)) = eval x := by
    ext
    · simp only [RingHom.comp_apply,hc,eval_C]
    · rw [eval_X]; rfl
  have h1 : eval x (X j) = 1 := by rw [eval_X,hx]
  refine ⟨h0,?_⟩
  change chartι j (prime w) = ambientPoint x h0
  rw [← chartEval_dehom _ _ (eval x) h1 w he]
  exact awayι_chartEval _ _ _ _ _ _

theorem ambient_smul {N : ℕ} (z : Fin N → ℂ) (hz : z ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (haz : a • z ≠ 0) : ambientPoint z hz = ambientPoint (a • z) haz := by
  have he : eval (a • z) = dilate (eval z) a := by ext <;> simp [dilate]
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d p hp
  have hd := (mem_homogeneousSubmodule d _).mp hp
  rw [mem_ambientPoint _ _ hd,mem_ambientPoint _ _ hd,he,dilate_homogeneous _ _ hd,
    mul_eq_zero_iff_left (pow_ne_zero d ha)]

end NcCubic.Paper.LinearAction
