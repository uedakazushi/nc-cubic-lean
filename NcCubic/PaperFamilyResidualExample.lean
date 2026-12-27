/- The one-block case with three centre coordinates is realizable. This
check also explains the bound "at least three": in a direction with
smooth conic at infinity, the residual surface can still have a vertex. -/
module
public import NcCubic.PaperFamilyResidualSelection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual.Sample
open MvPolynomial BlockRank Closure Integrals PlaneGradient

/-- Delete the independent Fermat block of the sharp example in
PaperZeroBlock. -/
def forms : Potentials 1 3 := fun _ => PlaneGradient.sharp 0

def cubic : Poly 1 3 := ∑ s, part forms s

theorem form_degree (s : Fin 1) : (forms s).IsHomogeneous 3 := sharp_homogeneous 0

theorem restriction : restrict (forms 0) = 0 := sharp_restrict

theorem explicit : cubic =
    ∑ i : Fin 3, (X (.inr i) * X (.inl (0,i)) ^ 2 + X (.inr i) ^ 3) := by
  simp [cubic,part,forms,PlaneGradient.sharp,blockVariable]

theorem dx (i : Fin 3) :
    pderiv (.inl (0,i)) cubic = 2 * X (.inr i) * X (.inl (0,i)) := by
  simp [explicit,pderiv_X,Pi.single_apply,mul_ite]
  ring

theorem du (i : Fin 3) :
    pderiv (.inr i) cubic = X (.inl (0,i)) ^ 2 + 3 * X (.inr i) ^ 2 := by
  simp [explicit,pderiv_X,Pi.single_apply,mul_ite,Finset.sum_add_distrib]

theorem smooth (x : Space 1 3) (hx : ∀ i, eval x (pderiv i cubic) = 0) : x = 0 := by
  have hau (i : Fin 3) : x (.inl (0,i)) = 0 ∧ x (.inr i) = 0 := by
    have ha := hx (.inl (0,i))
    have hu := hx (.inr i)
    rw [dx] at ha
    rw [du] at hu
    simp at ha hu
    rcases ha with h | h
    · exact ⟨by simpa [h] using hu,h⟩
    · exact ⟨h,by simpa [h] using hu⟩
  funext j
  rcases j with ⟨s,i⟩ | i
  · obtain rfl := Fin.eq_zero s
    exact (hau i).1
  · exact (hau i).2

def direction (z : ℂ) : Fin 3 → ℂ := ![1,1,z]

theorem discriminant (z : ℂ) :
    eval (direction z) (matrices (normal cubic)).det = 8*z := by
  have hn (i : Fin 3) : normal cubic i = X i ^ 2 := by simp [normal,du,along]
  rw [eval_det,Matrix.det_fin_three]
  simp [polar,combination,Fin.sum_univ_three,hn,pderiv_X,Pi.single_apply,direction]
  rw [map_ofNat]
  ring

def cone (z : ℂ) : Poly 1 1 := ∑ i : Fin 3, C (direction z i) * X (.inl (0,i))^2

theorem cone_factor {z : ℂ} (hz : z^3 = -2) :
    pull (linear 1 (direction z)) cubic = X (.inr 0) * cone z := by
  have hu : (C z : Poly 1 1)^3 = -2 := by rw [← map_pow,hz,map_neg,map_ofNat]
  simp [pull_explicit,explicit,coordinates,cone,direction,Fin.sum_univ_three,mul_pow,hu]
  ring

theorem vertex (z : ℂ) :
    ∃ y : Space 1 1, y ≠ 0 ∧ eval y (cone z) = 0 ∧
      ∀ j, eval y (pderiv j (cone z)) = 0 := by
  refine ⟨Pi.single (.inr 0) 1,?_,?_,?_⟩
  · intro he
    simpa using congrFun he (.inr 0)
  · simp [cone]
  · intro j
    simp [cone,Pi.single_apply,pderiv_X,apply_ite (eval _)]

theorem lower_sharp {z : ℂ} (e : Equation cubic (direction z) (cone z)) :
    (polar (cone z)).rank = 3 := by
  refine le_antisymm ?_ e.rank
  let s := Finset.univ.image (fun i : Fin 3 => (Sum.inl (0,i) : BlockIndex 1 1))
  refine (Matrix.rank_le_card_of_support_subset _ s ?_).trans
    (Finset.card_image_le.trans (by simp))
  rw [Function.support_subset_iff']
  rintro (⟨a,i⟩ | i) hi
  · obtain rfl := Fin.eq_zero a
    exact (hi (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  · ext j
    simp [Matrix.row,polar,cone,pderiv_X]

theorem cone_leaf (hg : General (f := forms) (F := cubic) rfl) {z : ℂ}
    (hz : z^3 = -2) : Fibre (f := forms) (F := cubic) rfl (direction z) (cone z) := by
  have hd : direction z ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨Q,hQ⟩ := hg.every _ hd (by rw [discriminant]; exact mul_ne_zero (by norm_num) hn)
  have he := hQ.equation.product.symm.trans (cone_factor hz)
  exact mul_left_cancel₀ (X_ne_zero _) he ▸ hQ

open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
attribute [local instance] MvPolynomial.gradedAlgebra

theorem realize :
    ∃ (F : CubicPolynomial 6) (hF : F.IsHomogeneous 3)
      (P : Trivector 6) (b : Module.Basis (BlockIndex 1 3) ℂ (CoordinateSpace 6)),
      F ≠ 0 ∧ Smooth (embedding F hF ≫
        Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 5) ∧
      polynomialInBasis F b = cubic ∧ HasBlockTrivector P b ∧ P ≠ 0 ∧
      SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F P)) ∧
      General (f := forms) (F := cubic) rfl := by
  let e : Fin 6 ≃ BlockIndex 1 3 := Fintype.equivOfCardEq (by simp [BlockIndex])
  let b := (Pi.basisFun ℂ (Fin 6)).reindex e
  let F := polynomialFromBasis b cubic
  have hF : F.IsHomogeneous 3 :=
    from_basis_homogeneous _ (total_homogeneous forms form_degree) b
  have hsum : polynomialInBasis F b = cubic := (polynomialBasisEquiv b).apply_symm_apply _
  have hiso : HasIsolatedGradientZero F := by
    apply (isolated_in_basis_iff F b).mp
    rw [hsum]
    exact smooth
  have hne := Geometry.polynomial_ne_zero_of_isolated_gradient (by decide : 0 < 6) hiso
  have hs := (smooth_iff_isolated_gradient (n := 4) F hF hne).mpr hiso
  let P := exteriorTrivectorEquiv 6
    (∑ s : Fin 1, exteriorPower.ιMulti ℂ 3 (fun j => b (.inl (s,j))))
  have hb : HasBlockTrivector P b :=
    (hasBlockTrivector_iff_exterior P b).mpr ((exteriorTrivectorEquiv 6).symm_apply_apply _)
  have hn : HasBlockNormalForm F P :=
    ⟨1,3,by decide,rfl,b,forms,form_degree,hb,hsum⟩
  refine ⟨F,hF,P,b,hne,hs,hsum,hb,normalForm_trivector_ne_zero hn,
    normalForm_satisfiesJacobi F P hn,?_⟩
  have hg := (zero_restriction_leaf 4 2 (by decide) rfl F hF hne hs P b forms form_degree
    hb hsum restriction).2.2
  have aux {G : Poly 1 3} (he : G = cubic) (h : General (f := forms) he) :
      General (f := forms) (F := cubic) rfl := by subst G; exact h
  exact aux hsum hg

theorem sharp_rank :
    ∃ (z : ℂ) (S : Set (Point 1 3)), z^3 = -2 ∧
      CubicLeaf (f := forms) (F := cubic) rfl S ∧
      Surface cubic (direction z) (cone z) S ∧
      SmoothConic (combination (normal cubic) (direction z)) ∧ (polar (cone z)).rank = 3 ∧
      ∃ y : Space 1 1, y ≠ 0 ∧ eval y (cone z) = 0 ∧
        ∀ j, eval y (pderiv j (cone z)) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hg⟩ := realize
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : ℂ) (by decide : 0 < 3)
  have hf := cone_leaf hg hz
  obtain ⟨S,x,hx,hd,hs⟩ := hf.exists_leaf
  exact ⟨z,S,hz,hs,hf.closure S hs x hx hd,hf.conic,lower_sharp hf.equation,vertex z⟩

end NcCubic.Paper.Residual.Sample
