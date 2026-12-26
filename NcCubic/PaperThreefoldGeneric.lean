/- Dense smooth cubic surfaces of the Fermat pencil. We exhibit a
point on the very open used for the statement. -/
module
public import NcCubic.PaperThreefoldSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open AlgebraicGeometry BlockRank MvPolynomial FermatThickening CubicLocus
open Closure Integrals Fibres PlaneGradient
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev F := total potentials
theorem block_sum : F = ∑ i, part potentials i := rfl
theorem deg : F.IsHomogeneous 3 := total_homogeneous _ degree_block

def testPolynomial : Poly 1 2 :=
  X (.inl (0,0)) * X (.inr 0) * (X (.inr 0)^3 + X (.inr 1)^3)

theorem test_degree : testPolynomial.IsHomogeneous 5 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    (((isHomogeneous_X _ _).pow 3).add ((isHomogeneous_X _ _).pow 3))

def testPoint : Space 1 2 :=
  Sum.elim (fun p => ![-1,0,0] p.2) ![1,0]

theorem test_point : eval testPoint F = 0 ∧ eval testPoint testPolynomial ≠ 0 := by
  rw [F,sum_block]
  norm_num [fermat,testPoint,testPolynomial,Fintype.sum_prod_type,Active,Fin.sum_univ_two,
    Fin.sum_univ_succ]

theorem test_generic : Generically F (fun x => RegularAt F x ∧ pair x 0 ≠ 0 ∧
    1 + slope x^3 ≠ 0) := by
  have hp := prime_cubic (by simp [BlockIndex]) deg isolated
  refine generic_of_homogeneous ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    test_degree ?_ ?_
  · rintro ⟨q,hq⟩
    exact test_point.2 (by rw [hq,map_mul,test_point.1,zero_mul])
  intro x _ h
  simp only [testPolynomial,map_mul,map_add,map_pow,eval_X,mul_ne_zero_iff] at h
  obtain ⟨⟨ha,h0⟩,hc⟩ := h
  have hx : x ≠ 0 := fun hz => h0 (congrFun hz (.inr 0))
  have hr : RegularAt F x := by
    apply (regular_iff block_sum planes.1 x).mpr
    constructor
    · intro s he
      obtain rfl := Fin.eq_zero s
      have hzero := congrFun he 0
      simp [F,grad,sum_block,fermat_active,ha] at hzero
    · intro he
      have hzero := congrFun he (.inl 0)
      simp [values,Log.system,h0] at hzero
  refine ⟨hx,hr,h0,?_⟩
  change 1 + (x (.inr 1) / x (.inr 0))^3 ≠ 0
  field_simp
  exact div_ne_zero hc (pow_ne_zero _ h0)

def SurfaceOf (x : Space 1 2) (S : Set (Point 1 2)) : Prop :=
  centerRatios x = ![1,slope x] ∧
  ClosureIn S (linear 1 (centerRatios x))
    (centerEquations potentials (centerRatios x) (ratios potentials x))
    (surfaceIdeal (slope x))

theorem all_leaves {x : Space 1 2} (hu : pair x 0 ≠ 0) (hz : eval x F = 0)
    {S : Set (Point 1 2)} (hs : CubicLeaf block_sum S) (hx : x ∈ coneOver S) :
    SurfaceOf x S := by
  have hp : eval x (Log.system potentials (pivot 0 2)) ≠ 0 := by
    simpa [Log.system,pivot,pair] using hu
  refine ⟨?_,leaf_equation hz hu (closure_data.2.every _ hs.leaf x hx hp)⟩
  funext j
  fin_cases j
  · exact div_self hu
  · rfl

theorem general_surface : Generically F (fun x => pair x 0 ≠ 0 ∧ 1 + slope x^3 ≠ 0 ∧
    Smooth (ResidualZero.structureMap (surfaceIdeal (slope x))) ∧
    ∃ S, x ∈ coneOver S ∧ CubicLeaf block_sum S ∧ SurfaceOf x S) := by
  apply test_generic.mono
  rintro x hz hx ⟨hr,hu,hc⟩
  have hv := ((regular_iff block_sum planes.1 x).mp hr).2
  obtain ⟨b,hb⟩ := (embedBase_range _ hv).mpr ((sumActive_values block_sum x).trans hz)
  have hm : Projectivization.mk ℂ x hx ∈ cubicFibre F potentials planes.1 b := by
    rw [cubicFibre_eq block_sum planes.1,hb]
    exact ⟨partialPoint_of_ne _, (rankAt_mk deg x hx).trans (regular_ranks hx hr).2⟩
  have hs := closure_data.1.cubic _ _ hm
  refine ⟨hu,hc,surface_smooth hc,_,⟨hx,mem_connectedComponentIn hm⟩,hs,?_⟩
  exact all_leaves hu hz hs ⟨hx,mem_connectedComponentIn hm⟩

end NcCubic.Paper.Threefold
