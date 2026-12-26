/- A linear family has smooth general projective fibre when variations
of the parameters independently vary all equations away from the vertex. -/
module

public import NcCubic.PaperZeroCIEliminate
public import NcCubic.PaperZeroCICriterion

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero.Parametric
open MvPolynomial

variable {τ σ ι : Type} [Fintype τ] [Fintype ι] {W : Type} [AddCommGroup W] [Module ℂ W]
    {V : Submodule ℂ W} (b : Module.Basis τ ℂ V) (f : W)
    (E : ι → W →ₗ[ℂ] MvPolynomial σ ℂ)

def point (p : τ → ℂ) : W := f + ∑ t, p t • (b t : W)

theorem point_range : Set.range (point b f) = {w | w - f ∈ V} := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    rw [Set.mem_ofPred_eq,point,add_sub_cancel_left]
    exact V.sum_mem fun t _ => V.smul_mem _ (b t).2
  · intro hw
    let v : V := ⟨w-f,hw⟩
    refine ⟨fun i => b.repr v i,?_⟩
    have he := congrArg V.subtype (b.sum_repr v)
    rw [map_sum] at he
    simp only [map_smul,Submodule.subtype_apply] at he
    rw [point,he]
    exact add_sub_cancel _ _

variable {L : Type} [Field L] [Algebra ℂ L] (φ : MvPolynomial σ ℂ →ₐ[ℂ] L)

theorem at_point (p : τ → ℂ) (D : W →ₗ[ℂ] MvPolynomial σ ℂ) :
    φ (D (point b f p)) =
      value (fun t => algebraMap ℂ L (p t)) φ (D f) (fun t => D (b t)) := by
  simp only [point,value,map_add,map_sum,map_smul,Algebra.smul_def,map_mul,φ.commutes]

theorem derivative_at_point (p : τ → ℂ) (D : W →ₗ[ℂ] MvPolynomial σ ℂ) (a : σ) :
    φ (pderiv a (D (point b f p))) =
      partialValue (fun t => algebraMap ℂ L (p t)) φ (D f) (fun t => D (b t)) a :=
  at_point b f φ p ((pderiv a).toLinearMap.comp D)

omit [Fintype τ] in
/-- It suffices to check the relation on the columns of any parameter basis. -/
theorem variations (c : ι → L) (hc : ∀ t, ∑ i, c i * φ (E i (b t)) = 0) (v : V) :
    ∑ i, c i * φ (E i v) = 0 := by
  let d := ((∑ i, c i • (φ.toLinearMap.comp (E i))).comp V.subtype)
  have hd : d = 0 := by
    apply b.ext
    intro t
    simpa only [d,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,AlgHom.toLinearMap_apply,smul_eq_mul,LinearMap.zero_apply] using hc t
  have he : d v = 0 := by rw [hd, LinearMap.zero_apply]
  simpa only [d,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,AlgHom.toLinearMap_apply,smul_eq_mul] using he

theorem general_rank [Fintype σ]
    (h : ParameterRank (fun i => E i f) (fun i t => E i (b t))) :
    Generally fun p => ProjectiveCondition (fun i => E i (point b f p)) := by
  let G := fun i => E i f
  let U := fun i t => E i (b t)
  choose g hg hm using (fun w => certificate G U w (generic G U h))
  have hgen : Generally (fun p => ∀ w, eval p (g w) ≠ 0) :=
    Generally.all (P := fun w p => eval p (g w) ≠ 0) fun w => ⟨g w,hg w,fun _ hp => hp⟩
  refine hgen.mono ?_
  rintro p hp L _ _ φ ⟨a,ha⟩ hv c hr i
  by_contra hi
  let q := fun t => algebraMap ℂ L (p t)
  have hz (j) : value q φ (G j) (U j) = 0 := (at_point b f φ p (E j)).symm.trans (hv j)
  have hc (x) : ∑ j, c j * partialValue q φ (G j) (U j) x = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (hr x)
    intro j _
    exact congrArg (c j * ·) (derivative_at_point b f φ p (E j) x).symm
  have he := specialize_mem G U (a,i) q φ c (φ (X a) * c i)⁻¹ _ (hm (a,i)) hz hc
    (inv_mul_cancel₀ (mul_ne_zero ha hi))
  have heq : (aeval q : MvPolynomial τ ℂ →ₐ[ℂ] L) =
      (Algebra.ofId ℂ L).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro t
    rw [aeval_X,AlgHom.comp_apply,aeval_X]; rfl
  rw [heq] at he
  apply hp (a,i)
  apply (algebraMap ℂ L).injective
  rw [map_zero]
  exact he

end NcCubic.Paper.ResidualZero.Parametric
