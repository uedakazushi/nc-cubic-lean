/- A maximal algebraically independent family of coordinates in the
normalized chart. -/
module
public import NcCubic.PaperRelativeTensorDifferential
public import NcCubic.PaperRelativeCubicDifferential
public import NcCubic.PaperRelativeJacobian

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial
variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m)

def coordinate : ChartVar e → Ambient N :=
  Sum.elim (fun i => exteriorCoordinate (selected e i)) (weightedCoordinate e)

theorem differential (a b : ChartVar e) : eval 0 (pderiv a (pull e (chart e) (coordinate e b))) =
    (1 : Matrix (ChartVar e) (ChartVar e) ℂ) a b := by
  rw [Matrix.one_apply]
  cases b with
  | inl i =>
    change eval 0 (pderiv a (pull e (chart e) (exteriorCoordinate (selected e i)))) = _
    rw [pull,evaluate_exteriorCoordinate,volume_coefficient]
    change eval 0 (pderiv a (∑ s, term e i s)) = _
    rw [map_sum,map_sum,Finset.sum_eq_single i.1]
    · exact derivative_self e i a
    · exact fun s _ h => (off_term e i s h a).2
    · simp
  | inr j => exact derivative_weighted e (chart e) (value_zero e) a j

def centered (i : ChartVar e) : Ambient N :=
  coordinate e i - algebraMap ℂ (Ambient N) (eval 0 (pull e (chart e) (coordinate e i)))

def imageMap : ChartRing e →ₐ[ℂ] Ambient N := aeval (centered e)

theorem chart_independent : Function.Injective ((pull e (chart e)).comp (imageMap e)) := by
  rw [imageMap,comp_aeval]
  apply jacobian_independent
  · intro i
    rw [centered,map_sub,map_sub,AlgHom.commutes]
    change _ - eval 0 (C _) = (0 : ℂ)
    rw [eval_C,sub_self]
  · intro i j
    rw [centered,map_sub,AlgHom.commutes]
    change eval 0 (pderiv i (pull e (chart e) (coordinate e j) - C _)) = _
    rw [map_sub,pderiv_C,sub_zero,differential]

def chartIdeal : Ideal (Ambient N) := RingHom.ker (pull e (chart e)).toRingHom
abbrev ClosureRing := Ambient N ⧸ chartIdeal e

instance chart_prime : (chartIdeal e).IsPrime := RingHom.ker_isPrime _

def embed : ClosureRing e →ₐ[ℂ] ChartRing e := Ideal.Quotient.liftₐ _ (pull e (chart e)) (fun _ h => h)

theorem embed_injective : Function.Injective (embed e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
  exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr h

def parameters : ChartRing e →ₐ[ℂ] ClosureRing e :=
  (Ideal.Quotient.mkₐ ℂ (chartIdeal e)).comp (imageMap e)

theorem parameters_injective : Function.Injective (parameters e) := by
  intro p q h
  exact chart_independent e (congrArg (embed e) h)

end NcCubic.Paper.Relative
