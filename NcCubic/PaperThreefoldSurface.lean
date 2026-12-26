/- The normalized equation of the cubic surface on a noncentral
fibre of the pencil. Its projective smoothness is a scheme statement. -/
module
public import NcCubic.PaperThreefoldPencil
public import NcCubic.PaperZeroCIGeneral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open AlgebraicGeometry BlockRank MvPolynomial FermatThickening
open Closure Integrals PlaneGradient
open Geometry.CanonicalHypersurface (equationIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

def surface (c : ℂ) : Poly 1 1 :=
  (∑ i : Active 1, X (.inl i)^3) + C (1+c^3) * X (.inr 0)^3

theorem surface_degree (c : ℂ) : (surface c).IsHomogeneous 3 :=
  (IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X _ _).pow 3).add
    (((isHomogeneous_X _ _).pow 3).C_mul _)

abbrev surfaceIdeal (c : ℂ) := equationIdeal (surface c) (surface_degree c)

theorem surface_isolated {c : ℂ} (hc : 1+c^3 ≠ 0) : Degeneracy.Isolated (surface c) := by
  intro x h
  funext j
  rcases j with i | j
  · have hd : pderiv (.inl i) (surface c) = 3 * X (.inl i)^2 := by
      simp [surface,pderiv_X,Pi.single_apply,mul_ite]
    simpa [hd] using h (.inl i)
  · obtain rfl := Fin.eq_zero j
    have hd : pderiv (.inr 0) (surface c) = C (1+c^3) * (3 * X (.inr 0)^2) := by
      simp [surface,pderiv_X]
    simpa [hd,hc] using h (.inr 0)

theorem surface_smooth {c : ℂ} (hc : 1+c^3 ≠ 0) :
    Smooth (ResidualZero.structureMap (surfaceIdeal c)) := by
  refine ResidualZero.projective_smooth (fun _ : Unit => surface c) _ ?_
    (fun _ => ⟨3,surface_degree c⟩) ?_
  · rw [Set.range_const]; rfl
  rintro L _ _ φ ⟨a,ha⟩ _ d hd i
  by_contra hn
  apply ha
  apply ResidualZero.vertex (surface_degree c) (surface_isolated hc) φ.toRingHom
  intro j
  have he : d i * φ (pderiv j (surface c)) = 0 := by simpa using hd j
  exact (mul_eq_zero.mp he).resolve_left hn

def slope (x : Space 1 2) := pair x 1 / pair x 0

theorem block_eq : part potentials 0 = fermat 1 2 := by
  have he := sum_block
  rw [total,Fintype.sum_unique] at he
  exact he

set_option maxHeartbeats 600000 in
theorem surface_equations {x : Space 1 2} (hz : eval x (total potentials) = 0)
    (hu : pair x 0 ≠ 0) (s : Fin 1) :
    centerEquations potentials (centerRatios x) (ratios potentials x) s =
      C ((3:ℂ)⁻¹) * surface (slope x) := by
  obtain rfl := Fin.eq_zero s
  have hd := ratio_sum (show total potentials = ∑ i, part potentials i from rfl) hz
  change (∑ i : Fin 1, ratios potentials x i) = 0 at hd
  rw [Fintype.sum_unique] at hd
  have h1 : centerRatios x 0 = 1 := div_self hu
  apply MvPolynomial.funext
  intro y
  rw [center_eval,show ratios potentials x 0 = 0 from hd,zero_mul,sub_zero,block_eq]
  have hem (i : Active 1) :
      linear 1 (centerRatios x) y (.inl i) = y (.inl i) := rfl
  simp only [fermat,surface,Fin.sum_univ_two,map_mul,map_add,map_pow,map_sum,eval_C,eval_X,
    linear_center,h1,one_mul,hem,show centerRatios x 1 = slope x from rfl]
  ring

theorem leaf_equation {S : Set (Point 1 2)} {x : Space 1 2}
    (hz : eval x (total potentials) = 0) (hu : pair x 0 ≠ 0) (hd : Description potentials S x) :
    ClosureIn S (linear 1 (centerRatios x))
      (centerEquations potentials (centerRatios x) (ratios potentials x))
      (surfaceIdeal (slope x)) := by
  obtain ⟨_,I,hI⟩ := hd
  have he : I = surfaceIdeal (slope x) := by
    apply HomogeneousIdeal.ext
    rw [hI.scheme.generated,funext (surface_equations hz hu),Set.range_const,
      Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr
        (inv_ne_zero (by norm_num : (3:ℂ) ≠ 0))).map C)]
    rfl
  exact he ▸ hI

end NcCubic.Paper.Threefold
