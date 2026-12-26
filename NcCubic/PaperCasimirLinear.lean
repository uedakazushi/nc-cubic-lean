/- Degree-one central polynomials in the block normal form. -/
module
public import NcCubic.PaperCasimirPolynomial
public import NcCubic.HessianCompatibility
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Casimir
open MvPolynomial Geometry HessianCompatibility
variable {N k m : ℕ}

/-- A covector as its actual homogeneous coordinate polynomial. -/
def linear (N : ℕ) : Covector N →ₗ[ℂ] CubicPolynomial N where
  toFun α := ∑ i, C (α (Pi.single i 1)) * X i
  map_add' α β := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c α := by simp [smul_eq_C_mul, Finset.mul_sum, mul_assoc]

theorem linear_degree (α : Covector N) : (linear N α).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  exact fun _ _ => isHomogeneous_C_mul_X _ _

theorem eval_linear (α : Covector N) (x : CoordinateSpace N) :
    eval x (linear N α) = α x := by
  have he := congrArg (fun β : Covector N => β x) (covector_eq_sum α)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, coordinateCovector, LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul] at he
  simpa [linear] using he.symm

theorem linear_injective (N : ℕ) : Function.Injective (linear N) := by
  intro α β h
  apply LinearMap.ext
  intro x
  rw [← eval_linear, h, eval_linear]

theorem linear_ne_zero {α : Covector N} (h : α ≠ 0) : linear N α ≠ 0 := by
  rw [← map_zero (linear N)]
  exact (linear_injective N).ne h

theorem linear_irreducible {α : Covector N} (h : α ≠ 0) : Irreducible (linear N α) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · exact (linear_degree α).totalDegree (linear_ne_zero h)
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  intro hx0
  apply linear_ne_zero h
  apply MvPolynomial.ext
  intro i
  exact zero_dvd_iff.mp (hx0 ▸ hx i)

theorem exists_linear (G : CubicPolynomial N) (hG : G.IsHomogeneous 1) :
    ∃ α, linear N α = G := by
  let α : Covector N := {
    toFun x := eval x G
    map_add' := CubicDifferential.eval_linear_add hG
    map_smul' := CubicDifferential.eval_linear_smul hG }
  refine ⟨α, ?_⟩
  apply MvPolynomial.funext
  intro x
  exact eval_linear α x

theorem pderiv_linear (α : Covector N) (i : Fin N) :
    pderiv i (linear N α) = C (α (Pi.single i 1)) := by
  simp [linear,pderiv_X,Pi.single_apply]

/-- Coefficient of the Hamiltonian of a linear form as a gradient
combination with constant coefficients. -/
theorem linear_gradient (F : CubicPolynomial N) (P : Trivector N)
    (α : Covector N) (j : Fin N) :
    gradientContract2 (linear N α) (contractionCoefficients F P) j =
      ∑ a, C (contraction P α (coordinateCovector j) a) * pderiv a F := by
  have he := congrArg (fun β => contraction P β (coordinateCovector j)) (covector_eq_sum α)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at he
  rw [he]
  simp only [gradientContract2, pderiv_linear, contractionCoefficients, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  change C (trivectorCoefficient P i j a) * pderiv a F * C (α (Pi.single i 1)) =
    C (α (Pi.single i 1)) * C (trivectorCoefficient P i j a) * pderiv a F
  ring

theorem linear_central_iff (F : CubicPolynomial N) (P : Trivector N)
    (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F) (α : Covector N) :
    Central F P (linear N α) ↔ ∀ β γ, P ![α,β,γ] = 0 := by
  rw [central_iff]
  constructor
  · intro h β γ
    have hz (j) : contraction P α (coordinateCovector j) = 0 :=
      GradientIndependence.constant_syzygy_zero hF hgrad _ ((linear_gradient F P α j).symm.trans (h j))
    rw [← contraction_eval, covector_eq_sum β]
    simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero, map_zero]
  · intro h j
    rw [linear_gradient]
    have hz : contraction P α (coordinateCovector j) = 0 := by
      funext a
      exact h (coordinateCovector j) (coordinateCovector a)
    simp [hz]

/-- Contraction with two successive block coordinates extracts the remaining
coordinate of the covector α, with cyclic order fixing the sign. -/
theorem block_eval (P : Trivector N)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (hP : HasBlockTrivector P b) (α : Covector N) (s : Fin k) (i : Fin 3) :
    P ![α, b.coord (Sum.inl (s,i+1)), b.coord (Sum.inl (s,i+2))] = α (b (Sum.inl (s,i))) := by
  rw [hP, Finset.sum_eq_single s]
  · erw [Matrix.det_fin_three]
    fin_cases i <;> norm_num [Module.Basis.coord_apply]
  · intro t _ ht
    apply Matrix.det_eq_zero_of_row_eq_zero 1
    intro j
    simp [Module.Basis.coord_apply, Ne.symm ht]
  · simp

theorem block_central_iff (F : CubicPolynomial N) (P : Trivector N)
    (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (hP : HasBlockTrivector P b) (α : Covector N) :
    Central F P (linear N α) ↔ ∀ s i, α (b (Sum.inl (s,i))) = 0 := by
  rw [linear_central_iff F P hF hgrad]
  constructor
  · intro h s i
    exact (block_eval P b hP α s i).symm.trans (h _ _)
  · intro h β γ
    rw [hP]
    apply Finset.sum_eq_zero
    intro s _
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    exact h s

/-- The coordinate inclusion for the variables denoted u in the paper. -/
def passive (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)) :
    (Fin m → ℂ) →ₗ[ℂ] Covector N where
  toFun c := ∑ j, c j • b.coord (Sum.inr j)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

variable (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))

theorem passive_inr (c : Fin m → ℂ) (j : Fin m) :
    passive b c (b (Sum.inr j)) = c j := by
  simp [passive,LinearMap.sum_apply,Module.Basis.coord_apply,Finsupp.single_apply]

theorem passive_inl (c : Fin m → ℂ) (s : Fin k) (i : Fin 3) :
    passive b c (b (Sum.inl (s,i))) = 0 := by
  simp [passive,LinearMap.sum_apply,Module.Basis.coord_apply]

theorem passive_injective : Function.Injective (passive b) := by
  intro c c' h
  funext j
  rw [← passive_inr b c, h, passive_inr]

theorem mem_passive (α : Covector N) :
    α ∈ (passive b).range ↔ ∀ s i, α (b (Sum.inl (s,i))) = 0 := by
  constructor
  · rintro ⟨c,rfl⟩
    exact passive_inl b c
  · intro h
    refine ⟨fun j => α (b (Sum.inr j)), ?_⟩
    apply b.ext
    rintro (⟨s,i⟩|j)
    · rw [passive_inl, h]
    · rw [passive_inr]

def u (j : Fin m) := linear N (b.coord (Sum.inr j))

theorem u_linearIndependent : LinearIndependent ℂ (u b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h j
  have hz : passive b c = 0 := by
    apply linear_injective N
    rw [map_zero]
    change linear N (∑ j, c j • b.coord (Sum.inr j)) = 0
    simpa only [map_sum, map_smul, u] using
      (show (∑ j, c j • u b j) = 0 from h)
  rw [← passive_inr b c, hz]
  rfl

theorem passive_span :
    ((linear N).comp (passive b)).range = Submodule.span ℂ (Set.range (u b)) := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    change linear N (∑ j, c j • b.coord (Sum.inr j)) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [u, passive, Pi.single_apply]

/-- Literal degree-one polynomials form the span of the passive coordinates. -/
theorem linear_center (F : CubicPolynomial N) (P : Trivector N)
    (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F)
    (hP : HasBlockTrivector P b) (G : CubicPolynomial N) :
    G.IsHomogeneous 1 ∧ Central F P G ↔ G ∈ Submodule.span ℂ (Set.range (u b)) := by
  rw [← passive_span]
  constructor
  · rintro ⟨hG,hc⟩
    obtain ⟨α,rfl⟩ := exists_linear G hG
    obtain ⟨c,rfl⟩ := (mem_passive b α).mpr ((block_central_iff F P hF hgrad b hP α).mp hc)
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨linear_degree _,(block_central_iff F P hF hgrad b hP _).mpr (passive_inl b c)⟩

end NcCubic.Paper.Casimir
