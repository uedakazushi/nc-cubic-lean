/- Lifting a prescribed representative of a coordinate change and
integrating a matrix of infinitesimal displacements over a square-zero
ideal. No choice of scalar splitting is required. -/
module
public import NcCubic.PolarMovingChart
public import NcCubic.PaperAutSquareZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family MvPolynomial
open SchemeAut (transformed squareZero_mul squareZero_map)
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {N n : ℕ} {A B : Type} [CommRing A] [CommRing B] (e : A →+* B)
  (he : Function.Surjective e) (hk : RingHom.ker e ^ 2 = ⊥)

include he hk in
theorem unit_of_image (a : A) (h : IsUnit (e a)) : IsUnit a := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨c,rfl⟩ := he b
  have hc : a*c - 1 ∈ RingHom.ker e :=
    RingHom.mem_ker.mpr (by rw [map_sub,map_mul,hb,map_one,sub_self])
  refine isUnit_iff_exists_inv.mpr ⟨c*(2-a*c),?_⟩
  linear_combination -squareZero_mul _ hk hc hc

include he hk in
theorem invertible_matrix (M : Matrix (Fin N) (Fin N) A) (h : IsUnit (M.map e)) :
    IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply unit_of_image e he hk
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

include he hk in
theorem lift_change (g : Change N B) : ∃ k : Change N A, Change.base e k = g := by
  choose M hM using fun i j => he (g.1.val i j)
  let K := Matrix.of M
  have hK : K.map e = g.1.val := Matrix.ext hM
  have h := invertible_matrix e he hk K (hK.symm ▸ g.1.isUnit)
  obtain ⟨a,ha⟩ := he g.2.val
  have u := unit_of_image e he hk a (ha.symm ▸ g.2.isUnit)
  refine ⟨(h.unit,u.unit),Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · exact hK
  · exact ha

theorem linearForm_add_one (T : Matrix (Fin N) (Fin N) A) (j : Fin N) :
    linearForm (1+T) j = X j + linearForm T j := by
  simp [linearForm,Matrix.one_apply,ite_mul,add_mul,Finset.sum_add_distrib]

theorem linearForm_base (T : Matrix (Fin N) (Fin N) A) (j : Fin N) :
    map e (linearForm T j) = linearForm (T.map e) j := by
  simp only [linearForm,map_sum,map_mul,map_C,map_X,Matrix.map_apply]

theorem principal_ratio {R : Type} [CommRing R] {a b x y : R}
    (h : y - x = b - x*a) (h0 : a*(y-x) = 0) : x + b = (1+a)*y := by
  linear_combination -h - h0

include he hk in
theorem ker_chart_square (F : Equation (n+1) A) (i : Fin (n+1)) :
    RingHom.ker (F.baseChart e i) ^ 2 = ⊥ := by
  have h : RingHom.ker (F.baseChart e i) ≤ (RingHom.ker e).map (algebraMap A (F.Chart i)) :=
    SchemeAut.ker_le_map_of_isPushout _ _ _ _ (SchemeAut.chartPushout F (F.base e) e rfl i) he
  rw [eq_bot_iff,pow_two]
  have hp := squareZero_map _ hk (algebraMap A (F.Chart i))
  rw [pow_two] at hp
  exact (Ideal.mul_mono h h).trans hp.le

include he hk in
theorem integrate (T : Matrix (Fin N) (Fin N) A) (hT : T.map e = 0) :
    ∃ M : GLN N A, M.val = 1+T ∧ Matrix.GeneralLinearGroup.map e M = 1 := by
  have h : (1+T).map e = 1 := by
    rw [← RingHom.mapMatrix_apply,map_add,map_one,RingHom.mapMatrix_apply,hT,add_zero]
  have hu := invertible_matrix e he hk (1+T) (h.symm ▸ isUnit_one)
  exact ⟨hu.unit,rfl,Units.ext h⟩

include he hk in
theorem integrate_ratio (F : Equation (n+1) A)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) A) (hT : T.map e = 0)
    (M : GLN (n+1) A) (hM : M.val = 1+T)
    (i j : Fin (n+1)) (y : F.Chart i)
    (hy : y - F.chart i (X j) =
      F.chart i (linearForm T j) - F.chart i (X j) * F.chart i (linearForm T i)) :
    transformed F M i j = transformed F M i i * y := by
  have h0 (a : Fin (n+1)) : F.baseChart e i (F.chart i (linearForm T a)) = 0 := by
    rw [F.baseChart_chart,linearForm_base,hT]
    simp [linearForm]
  simp only [transformed,hM,linearForm_add_one,map_add,F.chart_self]
  apply principal_ratio hy
  apply squareZero_mul _ (ker_chart_square e he hk F i)
  · exact RingHom.mem_ker.mpr (h0 _)
  · exact RingHom.mem_ker.mpr (by rw [hy,map_sub,map_mul,h0,h0,mul_zero,sub_zero])

end NcCubic.Paper.Moving
