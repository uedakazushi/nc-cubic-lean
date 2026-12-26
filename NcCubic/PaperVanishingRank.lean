/- The cone equations have independent gradients at every nonzero
complex point. The converse Jacobian criterion is applied to the
actual normalized chart, without any smoothness assumption at the vertex. -/
module

public import NcCubic.PaperVanishingChart
public import NcCubic.PaperEllipticJacobian
public import NcCubic.PaperLogDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
open ResidualZero (FullRank slice sliceForms slice_span slice_dim)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} {Z : Variety r n}

theorem eval_slice (x : Z.Point) {a : Idx r} (ha : x.coord a = 1) :
    slice Z.ideal a ≤ RingHom.ker (eval x.coord) := by
  rw [slice,sup_le_iff,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_sub,
    eval_X,ha,map_one,sub_self]
  exact ⟨x.vanish,rfl⟩

theorem slice_rank (x : Z.Point) {a : Idx r} (ha : x.coord a = 1) :
    FullRank (sliceForms Z.F a) (aeval x.coord) := by
  let I := slice Z.ideal a
  let φ := Ideal.Quotient.lift I (eval x.coord) (eval_slice x ha)
  let q := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime _
  have := Z.chart_smooth a
  have hs : Algebra.IsSmoothAt ℂ q := by infer_instance
  have he : Ideal.span (Set.range (sliceForms Z.F a)) = I :=
    slice_span _ _ Z.presentation.ideal.symm _
  have hp : I ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top _) (eval_slice x ha)
  have hr := (Split.jacobian _ _ he (by
      rw [slice_dim Z.ci (d := n) (by simp [Idx,Z.dimension]) a hp,
        Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      simp only [Idx,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
      have := Z.dimensions
      norm_cast
      omega) q).mp hs
  let ψ := algebraMap ℂ q.ResidueField
  have hx (p : S r) : Split.image I q p = ψ (aeval x.coord p) := by
    have hz : Split.image I q (p - C (aeval x.coord p)) = 0 := by
      rw [Split.image_zero,Ideal.mem_comap,RingHom.mem_ker]
      change eval x.coord (p - C (aeval x.coord p)) = 0
      rw [map_sub,eval_C,aeval_eq_eval,sub_self]
    rwa [map_sub,sub_eq_zero,← algebraMap_eq,AlgHom.commutes] at hz
  intro c hc i
  apply ψ.injective
  rw [map_zero]
  refine hr (ψ ∘ c) ?_ i
  intro j
  simp_rw [Function.comp_apply,hx,← map_mul,← map_sum,hc,map_zero]

def scale (x : Z.Point) (t : ℂ) (ht : t ≠ 0) : Z.Point := by
  refine ⟨t • x.coord,smul_ne_zero ht x.ne,fun i => ?_⟩
  rw [Log.homogeneous_eval (Z.presentation.homogeneous i).2,x.zero,mul_zero]

theorem partial_scale (x : Vec r) (t : ℂ) (i : Z.Index) (j : Idx r) :
    eval (t • x) (pderiv j (Z.F i)) = t^(Z.d i - 1) * eval x (pderiv j (Z.F i)) :=
  Log.homogeneous_eval (Z.presentation.homogeneous i).2.pderiv _ _

theorem full_rank (x : Z.Point) : FullRank Z.F (aeval x.coord) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp x.ne
  change x.coord a ≠ 0 at ha
  let t := (x.coord a)⁻¹
  have ht : t ≠ 0 := inv_ne_zero ha
  let y := scale x t ht
  have hy : y.coord a = 1 := inv_mul_cancel₀ ha
  have hr : FullRank Z.F (aeval y.coord) := by
    intro c hc i
    exact slice_rank y hy (Sum.elim c (fun _ => 0)) (fun j => by
      simpa [Fintype.sum_sum_type,sliceForms] using hc j) (.inl i)
  intro c hc i
  have he : ∀ j, ∑ k, c k / t^(Z.d k - 1) * aeval y.coord (pderiv j (Z.F k)) = 0 := by
    intro j
    rw [show y.coord = t • x.coord from rfl]
    simp_rw [aeval_eq_eval,partial_scale,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht)]
    exact hc j
  exact (div_eq_zero_iff.mp (hr _ he i)).resolve_right (pow_ne_zero _ ht)

end NcCubic.Paper.LowTwist.Variety
