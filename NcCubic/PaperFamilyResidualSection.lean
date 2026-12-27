/- Cutting a cubic containing the active plane by the three-space
u = ct. Restriction of the residual equation to t = 0 is the indicated
linear combination of the normal derivatives of the original cubic. -/
module
public import NcCubic.PaperFamilyResidualQuadric
public import NcCubic.PaperClosureFibre
public import NcCubic.Geometry.HomogeneousDivision

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank PlaneGradient
open Closure (linear pull)
variable {m : ℕ} {F : Poly 1 (m+1)} {f : Potentials 1 (m+1)}

/-- The normal net, with all its parameters retained. -/
def normal (F : Poly 1 (m+1)) (a : Fin (m+1)) : MvPolynomial (Fin 3) ℂ :=
  aeval (along 0) (pderiv (.inr a) F)

theorem normal_degree (hF : F.IsHomogeneous 3) (a : Fin (m+1)) :
    (normal F a).IsHomogeneous 2 :=
  (hF.pderiv (i := Sum.inr a)).aeval _ (along_linear 0)

theorem basepoint_free (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (h0 : restrict (f 0) = 0)
    (hiso : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) :
    ∀ x, (∀ a, eval x (normal F a) = 0) → x = 0 := by
  intro x hx
  have hy : PlaneGradient.extend (m := m+1) (0 : Fin 1) x = 0 := by
    apply hiso
    rintro (⟨t,i⟩ | i) <;> rw [← eval_along]
    · rw [hsum,show (∑ s, part f s) = total f from rfl,active_vanish f hf 0 h0 t i,map_zero]
    · exact hx i
  funext i
  simpa [PlaneGradient.extend] using congrFun hy (Sum.inl (0,i))

theorem factor (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3)
    (h0 : restrict (f 0) = 0) (c : Fin (m+1) → ℂ) :
    ∃ Q : Poly 1 1, Q.IsHomogeneous 2 ∧ pull (linear 1 c) F = X (.inr 0) * Q := by
  have hpart : F = part f 0 := by simpa using hsum
  have hd : X (.inr 0) ∣ pull (linear 1 c) F := by
    simpa [Closure.centerEquations,Closure.planes,h0,hpart] using
      Closure.center_mod f c (0 : Fin 1 → ℂ) 0
  obtain ⟨p,hp⟩ := hd
  have h : (pull (linear 1 c) F).IsHomogeneous 3 :=
    (Closure.gradedPull (linear 1 c)).map_mem
      (show F ∈ homogeneousSubmodule _ ℂ 3 from hF)
  refine ⟨homogeneousComponent 2 p,homogeneousComponent_mem _ _,?_⟩
  rw [← Geometry.homogeneousComponent_mul_homogeneous_left p (isHomogeneous_X ℂ _),
    ← hp,homogeneousComponent_eq_self h]

def substitution (c : Fin (m+1) → ℂ) : BlockIndex 1 (m+1) → Poly 1 1 :=
  Sum.elim (fun i => X (.inl i)) (fun j => C (c j) * X (.inr 0))

theorem linear_pull (c : Fin (m+1) → ℂ) :
    pull (linear 1 c) = aeval (substitution c) := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro x
  rw [Closure.eval_pull,eval_X,aeval_X]
  rcases i with si | j
  · simpa [substitution] using Closure.linear_active c x si.1 si.2
  · simp [substitution,Closure.linear_center]

theorem at_zero (c : Fin (m+1) → ℂ) (G : Poly 1 (m+1)) :
    aeval (along 0) (pull (linear 1 c) G) = aeval (along 0) G := by
  apply MvPolynomial.funext
  intro x
  rw [eval_along,Closure.eval_pull,eval_along]
  congr 2
  funext i
  rcases i with si | j
  · rfl
  · simp [Closure.linear_center,PlaneGradient.extend]

theorem normal_derivative (c : Fin (m+1) → ℂ) (F : Poly 1 (m+1)) :
    pderiv (.inr 0) (pull (linear 1 c) F) =
      ∑ j, C (c j) * pull (linear 1 c) (pderiv (.inr j) F) := by
  rw [linear_pull,pderiv_aeval,Fintype.sum_sum_type]
  simp [substitution,pderiv_X,mul_comm]

theorem section_eq {c : Fin (m+1) → ℂ} {Q : Poly 1 1}
    (hQ : pull (linear 1 c) F = X (.inr 0) * Q) :
    aeval (along 0) Q = combination (normal F) c := by
  have he := congrArg (aeval (along (m := 1) (0 : Fin 1)) (R := ℂ))
    (normal_derivative c F)
  rw [hQ,pderiv_mul] at he
  have ht : along (m := 1) (0 : Fin 1) (.inr 0) = 0 := rfl
  simp only [map_sum,map_mul,at_zero] at he
  simpa [pderiv_X,ht,combination,normal] using he

/-- The x-derivatives commute with restriction to the fixed plane. -/
theorem tangent_derivative (Q : Poly 1 1) (i : Fin 3) :
    pderiv i (aeval (along 0) Q) = aeval (along 0) (pderiv (.inl (0,i)) Q) := by
  rw [pderiv_aeval,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [along,pderiv_X,Pi.single_apply]

theorem polar_section (Q : Poly 1 1) :
    polar (aeval (along 0) Q) =
      (polar Q).submatrix (fun i => .inl (0,i)) (fun i => .inl (0,i)) := by
  have h : PlaneGradient.extend (m := 1) (0 : Fin 1) 0 = 0 := by
    funext i
    cases i <;> simp [PlaneGradient.extend]
  ext i j
  simp only [polar,Matrix.of_apply,Matrix.submatrix_apply,tangent_derivative,eval_along,h]

theorem section_rank {Q : Poly 1 1} (hd : (polar (aeval (along 0) Q)).det ≠ 0) :
    3 ≤ (polar Q).rank ∧ ¬ X (.inr 0) ∣ Q := by
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  constructor
  · rw [polar_section] at hr
    exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)
  · rintro ⟨p,rfl⟩
    have he : aeval (along 0) (X (.inr 0) * p) = 0 := by simp [along]
    have hz : polar (0 : MvPolynomial (Fin 3) ℂ) = 0 := by ext; simp [polar]
    rw [he,hz] at hr
    simp at hr

/-- The residual quadric as a polynomial, with its section at infinity
and the saturated ideal of the cubic section. -/
structure Equation (F : Poly 1 (m+1)) (c : Fin (m+1) → ℂ) (Q : Poly 1 1) : Prop where
  degree : Q.IsHomogeneous 2
  product : pull (linear 1 c) F = X (.inr 0) * Q
  plane : aeval (along 0) Q = combination (normal F) c
  smooth_section : ∀ x, (∀ i, eval x (pderiv i (aeval (along 0) Q)) = 0) → x = 0
  rank : 3 ≤ (polar Q).rank
  coprime : ¬ X (.inr 0) ∣ Q
  prime : Prime Q
  saturated : ∀ p, (∃ n : ℕ, X (.inr 0) ^ n * p ∈ Ideal.span {pull (linear 1 c) F}) ↔
    p ∈ Ideal.span {Q}

theorem equation (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3)
    (h0 : restrict (f 0) = 0) {c : Fin (m+1) → ℂ}
    (hd : (polar (combination (normal F) c)).det ≠ 0) :
    ∃ Q, Equation F c Q := by
  obtain ⟨Q,hQ,he⟩ := factor hsum hF h0 c
  have hsec := section_eq he
  rw [← hsec] at hd
  obtain ⟨hr,hnd⟩ := section_rank hd
  have hp := prime_of_rank hQ hr
  refine ⟨Q,hQ,he,hsec,isolated ?_ hd,hr,hnd,hp,?_⟩
  · exact hQ.aeval _ (along_linear 0)
  · rw [he]
    exact saturation hQ hp _

end NcCubic.Paper.Residual
