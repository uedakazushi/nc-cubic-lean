/- Sums of points on the individual Grassmann cones factor through
the single reduced component algebra over arbitrary test rings. -/
module
public import NcCubic.PaperFermatGrassmann
public import NcCubic.PaperFermatTensor

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial
open scoped TensorProduct

variable {N : ℕ} {I : Type*} [Fintype I]
    {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Addition in the exterior-cube parameter space. -/
def pointSum (x : I → Param N →ₐ[ℂ] R) : Param N →ₐ[ℂ] R :=
  aeval fun s => ∑ i, x i (X s)

theorem pointSum_X (x : I → Param N →ₐ[ℂ] R) (s : JacobiEquations.Variables N) :
    pointSum x (X s) = ∑ i, x i (X s) := aeval_X _ _

theorem pointSum_u (x : I → Param N →ₐ[ℂ] R) (i : Triple N) :
    pointSum x (u i) = ∑ j, x j (u i) := by
  have hc (g : Param N →ₐ[ℂ] R) (t : ℂ) : g (C t) = algebraMap ℂ R t := g.commutes t
  rw [u_eq]
  simp only [map_sum,map_mul,hc,pointSum_X,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pointSum_comp (x : I → Param N →ₐ[ℂ] R) (g : R →ₐ[ℂ] S) :
    g.comp (pointSum x) = pointSum (fun i => g.comp (x i)) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply,pointSum_X,pointSum_X,map_sum]
  rfl

/-- Replace one point by an arbitrary test-ring point. This argument
retains nilpotents in the other factors as well as in the target ring. -/
theorem replace_one {J : Type*} [DecidableEq I] (j : I) (f : I → Param N →ₐ[ℂ] R)
    (q : Param N →ₐ[ℂ] S) (x : J → S →ₐ[ℂ] ℂ) (hx : ∀ a, (∀ k, x k a = 0) → a = 0)
    (p : Param N)
    (h : ∀ k, pointSum (Function.update f j (((Algebra.ofId ℂ R).comp (x k)).comp q)) p = 0)
    (y : S →ₐ[ℂ] R) : pointSum (Function.update f j (y.comp q)) p = 0 := by
  let F : I → Param N →ₐ[ℂ] S ⊗[ℂ] R :=
    Function.update (fun i => Algebra.TensorProduct.includeRight.comp (f i)) j
      (Algebra.TensorProduct.includeLeft.comp q)
  have he (z : S →ₐ[ℂ] R) :
      specializeLeft z (pointSum F p) = pointSum (Function.update f j (z.comp q)) p := by
    rw [← AlgHom.comp_apply, pointSum_comp]
    suffices hs : (fun i => (specializeLeft z).comp (F i)) = Function.update f j (z.comp q) by
      rw [hs]
    funext i
    dsimp only [F]
    by_cases hi : i = j
    · subst i
      rw [Function.update_self, Function.update_self, ← AlgHom.comp_assoc, specializeLeft_left]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, ← AlgHom.comp_assoc,
        specializeLeft_right, AlgHom.id_comp]
  have hz : pointSum F p = 0 :=
    joint_injective x hx _ (fun k => (he _).trans (h k))
  rw [← he, hz, map_zero]

variable (ρ : Partition N)

abbrev grassmannQuotient (B : Part ρ) := Ideal.Quotient.mkₐ ℂ (grassmannIdeal ρ B)

theorem points_sum (v : Part ρ → Frame N ℂ) :
    pointSum (fun B => (grassmannPoint ρ B (v B)).comp (grassmannQuotient ρ B)) =
      frames ρ (combine ρ v) := by
  apply algHom_ext
  intro i
  rw [pointSum_u, frames_u]
  apply Finset.sum_congr rfl
  intro B _
  change volume (mask ρ B (v B)) (u i) = _
  rw [volume_u]
  by_cases h : Inside ρ B i
  · rw [mask_in ρ B _ h, mask_in ρ B _ h, combine_plucker ρ v h]
  · rw [mask_out ρ B _ h, mask_out ρ B _ h]

theorem sum_le (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) :
    coneIdeal ρ ≤ RingHom.ker
      (pointSum (fun B => (x B).comp (grassmannQuotient ρ B))).toRingHom := by
  classical
  intro p hp
  let F (s : Finset (Part ρ)) (v : Part ρ → Frame N ℂ) (B : Part ρ) :=
    if B ∈ s then (x B).comp (grassmannQuotient ρ B)
    else ((Algebra.ofId ℂ R).comp (grassmannPoint ρ B (v B))).comp (grassmannQuotient ρ B)
  have he (s : Finset (Part ρ)) (v : Part ρ → Frame N ℂ) : pointSum (F s v) p = 0 := by
    induction s using Finset.induction_on generalizing v with
    | empty =>
      simp only [F, Finset.notMem_empty, ite_false, AlgHom.comp_assoc]
      rw [← pointSum_comp,points_sum,AlgHom.comp_apply,(coneIdeal_iff ρ p).mp hp _,map_zero]
    | @insert B s hs ih =>
      have hu : F (insert B s) v =
          Function.update (F s v) B ((x B).comp (grassmannQuotient ρ B)) := by
        funext C
        by_cases hC : C = B <;> simp [F,hC]
      rw [hu]
      apply replace_one B _ _ (grassmannPoint ρ B) (grassmann_separated ρ B)
      intro w
      have hu' : F s (Function.update v B w) = Function.update (F s v) B
          (((Algebra.ofId ℂ R).comp (grassmannPoint ρ B w)).comp (grassmannQuotient ρ B)) := by
        funext C
        by_cases hC : C = B
        · subst C
          simp [F,hs]
        · simp [F,hC]
      rw [← hu']
      exact ih _
  change pointSum _ p = 0
  simpa only [F, Finset.mem_univ, ite_true] using he Finset.univ 0

end NcCubic.Paper.Fermat
